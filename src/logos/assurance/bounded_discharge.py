"""Bounded Z3/SMT symbolic invariant discharge for transition kernels (BASANOS-242).

Unrolls a transition kernel up to ``bound`` steps in Z3 using exact mathematical integers paired
with declared integer-width ranges (``u8``..``u64``, ``i8``..``i64``, or custom bounds) to:
1. Prove bounded integer-overflow freedom across all reachable transitions up to ``bound`` steps.
2. Prove array-index bounds safety (``0 <= idx < len``) and refute off-by-one bugs with shortest
   concrete multi-step counterexample traces.
3. Discharge arbitrary state invariants over the bounded unrolling.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any

import z3

from ..contracts import LogosError
from ..counterexample import trace
from ..receipt import BOUNDED, REFUTED, UNKNOWN, Backend, Outcome, Subject, claim, issue, worst
from ..runners.process import Limits

_INT_TYPE_BOUNDS: dict[str, tuple[int, int]] = {
    "u8": (0, (1 << 8) - 1),
    "u16": (0, (1 << 16) - 1),
    "u32": (0, (1 << 32) - 1),
    "u64": (0, (1 << 64) - 1),
    "i8": (-(1 << 7), (1 << 7) - 1),
    "i16": (-(1 << 15), (1 << 15) - 1),
    "i32": (-(1 << 31), (1 << 31) - 1),
    "i64": (-(1 << 63), (1 << 63) - 1),
}


@dataclass(frozen=True)
class _VarSpec:
    name: str
    kind: str  # "int" or "bool"
    min_val: int | None = None
    max_val: int | None = None


def _parse_var_spec(name: str, raw: Mapping[str, Any]) -> _VarSpec:
    vtype = raw.get("type")
    if vtype == "bool":
        return _VarSpec(name=name, kind="bool")
    if vtype in _INT_TYPE_BOUNDS:
        lo, hi = _INT_TYPE_BOUNDS[vtype]
        if "min" in raw:
            lo = max(lo, int(raw["min"]))
        if "max" in raw:
            hi = min(hi, int(raw["max"]))
        if lo > hi:
            raise LogosError("INVALID_DOCUMENT", f"variable {name!r} has empty range [{lo}, {hi}]")
        return _VarSpec(name=name, kind="int", min_val=lo, max_val=hi)
    if vtype == "int":
        lo_opt = int(raw["min"]) if "min" in raw else None
        hi_opt = int(raw["max"]) if "max" in raw else None
        if lo_opt is not None and hi_opt is not None and lo_opt > hi_opt:
            raise LogosError("INVALID_DOCUMENT", f"variable {name!r} has empty range [{lo_opt}, {hi_opt}]")
        return _VarSpec(name=name, kind="int", min_val=lo_opt, max_val=hi_opt)
    raise LogosError("INVALID_DOCUMENT", f"unsupported kernel variable type {vtype!r} for {name!r}")


def _domain_formula(var: Any, spec: _VarSpec) -> list[Any]:
    out: list[Any] = []
    if spec.kind == "int":
        if spec.min_val is not None:
            out.append(var >= spec.min_val)
        if spec.max_val is not None:
            out.append(var <= spec.max_val)
    return out


def _compile_kernel_expr(expr: Any, env: Mapping[str, Any]) -> Any:
    if isinstance(expr, bool):
        return z3.BoolVal(expr)
    if isinstance(expr, int):
        return z3.IntVal(expr)
    if not isinstance(expr, Mapping):
        raise LogosError("INVALID_DOCUMENT", f"unsupported kernel expression: {expr!r}")
    if "var" in expr:
        vname = expr["var"]
        if vname not in env:
            raise LogosError("INVALID_DOCUMENT", f"unknown kernel variable {vname!r}")
        return env[vname]
    op = expr.get("op")
    args = expr.get("args", [])
    if not isinstance(op, str) or not isinstance(args, list):
        raise LogosError("INVALID_DOCUMENT", f"invalid kernel expression: {expr!r}")

    if op == "and":
        return z3.And(*[_compile_kernel_expr(a, env) for a in args])
    if op == "or":
        return z3.Or(*[_compile_kernel_expr(a, env) for a in args])
    if op == "not":
        if len(args) != 1:
            raise LogosError("INVALID_DOCUMENT", "not takes 1 argument")
        return z3.Not(_compile_kernel_expr(args[0], env))
    if op == "=>":
        if len(args) != 2:
            raise LogosError("INVALID_DOCUMENT", "=> takes 2 arguments")
        return z3.Implies(_compile_kernel_expr(args[0], env), _compile_kernel_expr(args[1], env))
    if op == "ite":
        if len(args) != 3:
            raise LogosError("INVALID_DOCUMENT", "ite takes 3 arguments")
        return z3.If(
            _compile_kernel_expr(args[0], env),
            _compile_kernel_expr(args[1], env),
            _compile_kernel_expr(args[2], env),
        )
    if len(args) != 2:
        raise LogosError("INVALID_DOCUMENT", f"operator {op!r} takes 2 arguments")
    left, right = _compile_kernel_expr(args[0], env), _compile_kernel_expr(args[1], env)
    if op == "+":
        return left + right
    if op == "-":
        return left - right
    if op == "*":
        return left * right
    if op == "div":
        return left / right
    if op == "mod":
        return left % right
    if op == "==":
        return left == right
    if op == "!=":
        return left != right
    if op == "<":
        return left < right
    if op == "<=":
        return left <= right
    if op == ">":
        return left > right
    if op == ">=":
        return left >= right
    raise LogosError("INVALID_DOCUMENT", f"unsupported kernel operator {op!r}")


def _eval_concrete(model: z3.ModelRef, var: Any, kind: str) -> int | bool:
    val = model.eval(var, model_completion=True)
    if kind == "bool":
        return bool(z3.is_true(val))
    return int(val.as_long()) if z3.is_int_value(val) else 0


def _build_steps(
    model: z3.ModelRef,
    state_specs: Mapping[str, _VarSpec],
    input_specs: Mapping[str, _VarSpec],
    state_vars: list[dict[str, Any]],
    input_vars: list[dict[str, Any]],
    action_vars: list[Any],
    transition_names: list[str],
    up_to_step: int,
    extra_at_end: Mapping[str, Any] | None = None,
) -> list[tuple[str | None, dict[str, Any]]]:
    steps: list[tuple[str | None, dict[str, Any]]] = []
    for t in range(up_to_step + 1):
        action_name: str | None = None
        if t > 0:
            act_val = model.eval(action_vars[t - 1], model_completion=True)
            idx = int(act_val.as_long()) if z3.is_int_value(act_val) else 0
            action_name = transition_names[idx] if 0 <= idx < len(transition_names) else f"step_{t}"
        state_snapshot: dict[str, Any] = {
            vname: _eval_concrete(model, state_vars[t][vname], spec.kind)
            for vname, spec in state_specs.items()
        }
        if t > 0 and input_specs:
            state_snapshot["_inputs"] = {
                iname: _eval_concrete(model, input_vars[t - 1][iname], ispec.kind)
                for iname, ispec in input_specs.items()
            }
        steps.append((action_name, state_snapshot))
    if extra_at_end:
        steps.append((str(extra_at_end.get("action") or "violation"), dict(extra_at_end)))
    return steps


def discharge_bounded_invariant(
    kernel_spec: Mapping[str, Any],
    *,
    bound: int | None = None,
    limits: Limits = Limits(),  # noqa: B008
) -> dict[str, Any]:
    """Perform bounded Z3/SMT symbolic verification of a transition kernel.

    Proves bounded integer-overflow freedom, array-index bounds safety (catching off-by-one bugs),
    and custom state invariants up to ``bound`` steps, returning a minimal counterexample witness
    on the shortest failing step if any property is refuted.
    """
    if not isinstance(kernel_spec, Mapping):
        raise LogosError("INVALID_DOCUMENT", "kernel_spec must be an object")
    name = str(kernel_spec.get("name") or "bounded_kernel")

    def _run() -> Outcome:
        raw_bound = bound if bound is not None else kernel_spec.get("bound", kernel_spec.get("steps", 8))
        if isinstance(raw_bound, bool) or not isinstance(raw_bound, int) or raw_bound < 1 or raw_bound > 200:
            raise LogosError("INVALID_DOCUMENT", "bound/steps must be an integer in 1..200")

        raw_state = kernel_spec.get("state") if "state" in kernel_spec else kernel_spec.get("variables")
        if not isinstance(raw_state, Mapping) or not raw_state:
            raise LogosError("INVALID_DOCUMENT", "kernel_spec must declare non-empty `state`/`variables`")
        state_specs = {k: _parse_var_spec(k, v) for k, v in raw_state.items()}

        raw_inputs = kernel_spec.get("inputs", {})
        if not isinstance(raw_inputs, Mapping):
            raise LogosError("INVALID_DOCUMENT", "kernel_spec.inputs must be an object")
        input_specs = {k: _parse_var_spec(k, v) for k, v in raw_inputs.items()}
        if overlap := sorted(set(state_specs) & set(input_specs)):
            raise LogosError("INVALID_DOCUMENT", f"state and input variables overlap: {', '.join(overlap)}")

        raw_arrays = kernel_spec.get("arrays", {})
        if not isinstance(raw_arrays, Mapping):
            raise LogosError("INVALID_DOCUMENT", "kernel_spec.arrays must be an object")
        arrays: dict[str, Any] = {}
        for aname, aspec in raw_arrays.items():
            if not isinstance(aspec, Mapping) or "length" not in aspec:
                raise LogosError("INVALID_DOCUMENT", f"array {aname!r} must declare `length`")
            arrays[str(aname)] = aspec["length"]

        if "init" not in kernel_spec:
            raise LogosError("INVALID_DOCUMENT", "kernel_spec must declare `init`")

        raw_transitions = kernel_spec.get("transitions")
        if raw_transitions is None and "transition" in kernel_spec:
            raw_transitions = [kernel_spec["transition"]]
        if not isinstance(raw_transitions, list) or not raw_transitions:
            raise LogosError("VACUOUS_SPEC_ERROR", "kernel_spec declares no transitions")
        for idx, tr in enumerate(raw_transitions):
            if not isinstance(tr, Mapping) or not isinstance(tr.get("name"), str) or not tr["name"]:
                raise LogosError("INVALID_DOCUMENT", f"transitions[{idx}] must have a non-empty string name")
            if not isinstance(tr.get("updates", {}), Mapping):
                raise LogosError("INVALID_DOCUMENT", f"transitions[{idx}].updates must be an object")

        raw_invariants = kernel_spec.get("invariants", [])
        if not isinstance(raw_invariants, list):
            raise LogosError("INVALID_DOCUMENT", "kernel_spec.invariants must be a list")

        # Build symbolic state/input frames for steps 0..raw_bound
        state_vars: list[dict[str, Any]] = []
        for t in range(raw_bound + 1):
            frame: dict[str, Any] = {}
            for vname, vspec in state_specs.items():
                frame[vname] = z3.Bool(f"{vname}@{t}") if vspec.kind == "bool" else z3.Int(f"{vname}@{t}")
            state_vars.append(frame)

        input_vars: list[dict[str, Any]] = []
        action_vars: list[Any] = []
        for t in range(raw_bound):
            iframe: dict[str, Any] = {}
            for iname, ispec in input_specs.items():
                iframe[iname] = z3.Bool(f"{iname}@{t}") if ispec.kind == "bool" else z3.Int(f"{iname}@{t}")
            input_vars.append(iframe)
            action_vars.append(z3.Int(f"_action@{t}"))

        transition_names = [str(tr["name"]) for tr in raw_transitions]

        # Check vacuity: init satisfiable & at least one transition enabled from init
        solver = z3.Solver()
        solver.set("timeout", max(200, int(limits.seconds * 1000)))

        init_constraints: list[Any] = []
        for vname, vspec in state_specs.items():
            init_constraints.extend(_domain_formula(state_vars[0][vname], vspec))
        init_constraints.append(_compile_kernel_expr(kernel_spec["init"], state_vars[0]))
        solver.add(*init_constraints)

        if solver.check() != z3.sat:
            raise LogosError("VACUOUS_SPEC_ERROR", "no initial state satisfies init within declared bounds")

        # Check at least one transition can fire at step 0
        step0_env = {**state_vars[0], **input_vars[0]}
        step0_input_dom = [c for iname, ispec in input_specs.items() for c in _domain_formula(input_vars[0][iname], ispec)]
        step0_guards = [_compile_kernel_expr(tr.get("guard", True), step0_env) for tr in raw_transitions]
        if solver.check(*step0_input_dom, z3.Or(*step0_guards)) != z3.sat:
            raise LogosError("VACUOUS_SPEC_ERROR", "no transition guard is satisfiable from any initial state")

        has_overflow_checks = False
        has_array_checks = False
        overflow_ok = True
        array_ok = True
        invariant_ok: dict[str, bool] = {str(inv["name"]): True for inv in raw_invariants}
        counterexample = None
        violation_detail: dict[str, Any] | None = None
        timed_out = False

        # Step-by-step BMC unrolling t = 0 .. raw_bound
        for t in range(raw_bound + 1):
            # 1. Check custom invariants at state t
            for inv in raw_invariants:
                inv_name = str(inv["name"])
                if not invariant_ok[inv_name]:
                    continue
                inv_expr = _compile_kernel_expr(inv["expr"], state_vars[t])
                verdict = solver.check(z3.Not(inv_expr))
                if verdict == z3.sat:
                    invariant_ok[inv_name] = False
                    if violation_detail is None:
                        m = solver.model()
                        violation_detail = {"property": inv_name, "kind": "invariant", "step": t}
                        steps = _build_steps(m, state_specs, input_specs, state_vars, input_vars, action_vars, transition_names, t)
                        counterexample = trace(name, inv_name, "invariant", steps, source="z3", minimal=True)
                elif verdict == z3.unknown:
                    timed_out = True

            if t == raw_bound:
                break

            step_env = {**state_vars[t], **input_vars[t]}
            in_dom = [c for iname, ispec in input_specs.items() for c in _domain_formula(input_vars[t][iname], ispec)]

            # 2. Check overflow freedom and array bounds for each transition at step t
            for tr_idx, tr in enumerate(raw_transitions):
                tr_name = transition_names[tr_idx]
                guard_expr = _compile_kernel_expr(tr.get("guard", True), step_env)
                updates: Mapping[str, Any] = tr.get("updates", {})

                # 2a. Explicit checked_ops overflow obligations
                for op_idx, cop in enumerate(tr.get("checked_ops", [])):
                    has_overflow_checks = True
                    label = str(cop.get("label") or f"{tr_name}.checked_op_{op_idx}")
                    ctype = str(cop.get("type", "u32"))
                    if ctype not in _INT_TYPE_BOUNDS:
                        raise LogosError("INVALID_DOCUMENT", f"unknown integer type {ctype!r} in checked_ops")
                    lo, hi = _INT_TYPE_BOUNDS[ctype]
                    val_expr = _compile_kernel_expr(cop["expr"], step_env)
                    verdict = solver.check(*in_dom, guard_expr, z3.Or(val_expr < lo, val_expr > hi))
                    if verdict == z3.sat:
                        overflow_ok = False
                        if violation_detail is None:
                            m = solver.model()
                            concrete_val = _eval_concrete(m, val_expr, "int")
                            violation_detail = {
                                "property": "integer_overflow_free",
                                "kind": "overflow",
                                "step": t,
                                "action": tr_name,
                                "label": label,
                                "value": concrete_val,
                                "bounds": [lo, hi],
                            }
                            steps = _build_steps(
                                m, state_specs, input_specs, state_vars, input_vars, action_vars, transition_names, t,
                                extra_at_end={**violation_detail, "inputs": {iname: _eval_concrete(m, input_vars[t][iname], ispec.kind) for iname, ispec in input_specs.items()}},
                            )
                            counterexample = trace(name, "integer_overflow_free", "invariant", steps, source="z3", minimal=True)
                    elif verdict == z3.unknown:
                        timed_out = True

                # 2b. State variable update overflow obligations
                for vname, uexpr in updates.items():
                    if vname not in state_specs:
                        raise LogosError("INVALID_DOCUMENT", f"transition {tr_name!r} updates unknown variable {vname!r}")
                    vspec = state_specs[vname]
                    if vspec.kind != "int" or (vspec.min_val is None and vspec.max_val is None):
                        continue
                    has_overflow_checks = True
                    next_val = _compile_kernel_expr(uexpr, step_env)
                    oob_parts: list[Any] = []
                    if vspec.min_val is not None:
                        oob_parts.append(next_val < vspec.min_val)
                    if vspec.max_val is not None:
                        oob_parts.append(next_val > vspec.max_val)
                    verdict = solver.check(*in_dom, guard_expr, z3.Or(*oob_parts))
                    if verdict == z3.sat:
                        overflow_ok = False
                        if violation_detail is None:
                            m = solver.model()
                            concrete_val = _eval_concrete(m, next_val, "int")
                            violation_detail = {
                                "property": "integer_overflow_free",
                                "kind": "overflow",
                                "step": t,
                                "action": tr_name,
                                "variable": vname,
                                "value": concrete_val,
                                "bounds": [vspec.min_val, vspec.max_val],
                            }
                            steps = _build_steps(
                                m, state_specs, input_specs, state_vars, input_vars, action_vars, transition_names, t,
                                extra_at_end={**violation_detail, "inputs": {iname: _eval_concrete(m, input_vars[t][iname], ispec.kind) for iname, ispec in input_specs.items()}},
                            )
                            counterexample = trace(name, "integer_overflow_free", "invariant", steps, source="z3", minimal=True)
                    elif verdict == z3.unknown:
                        timed_out = True

                # 2c. Array index bounds obligations (0 <= index < length)
                for acc_idx, access in enumerate(tr.get("array_accesses", [])):
                    has_array_checks = True
                    arr_name = str(access.get("array", ""))
                    if arr_name not in arrays:
                        raise LogosError("INVALID_DOCUMENT", f"transition {tr_name!r} accesses undeclared array {arr_name!r}")
                    idx_expr = _compile_kernel_expr(access["index"], step_env)
                    len_expr = _compile_kernel_expr(arrays[arr_name], step_env)
                    label = str(access.get("label") or f"{tr_name}.{arr_name}[{acc_idx}]")
                    verdict = solver.check(*in_dom, guard_expr, z3.Or(idx_expr < 0, idx_expr >= len_expr))
                    if verdict == z3.sat:
                        array_ok = False
                        if violation_detail is None:
                            m = solver.model()
                            concrete_idx = _eval_concrete(m, idx_expr, "int")
                            concrete_len = _eval_concrete(m, len_expr, "int")
                            violation_detail = {
                                "property": "array_bounds_safe",
                                "kind": "array_bounds",
                                "step": t,
                                "action": tr_name,
                                "array": arr_name,
                                "label": label,
                                "index": concrete_idx,
                                "length": concrete_len,
                                "off_by_one": concrete_idx == concrete_len or concrete_idx == -1,
                            }
                            steps = _build_steps(
                                m, state_specs, input_specs, state_vars, input_vars, action_vars, transition_names, t,
                                extra_at_end={**violation_detail, "inputs": {iname: _eval_concrete(m, input_vars[t][iname], ispec.kind) for iname, ispec in input_specs.items()}},
                            )
                            counterexample = trace(name, "array_bounds_safe", "invariant", steps, source="z3", minimal=True)
                    elif verdict == z3.unknown:
                        timed_out = True

            # Stop unrolling early once a shortest counterexample has been found
            if violation_detail is not None:
                break

            # 3. Advance transition relation from step t to step t+1
            solver.add(*in_dom)
            branch_clauses: list[Any] = []
            for tr_idx, tr in enumerate(raw_transitions):
                guard_expr = _compile_kernel_expr(tr.get("guard", True), step_env)
                updates = tr.get("updates", {})
                eqs: list[Any] = [action_vars[t] == tr_idx, guard_expr]
                for vname in state_specs:
                    if vname in updates:
                        eqs.append(state_vars[t + 1][vname] == _compile_kernel_expr(updates[vname], step_env))
                    else:
                        eqs.append(state_vars[t + 1][vname] == state_vars[t][vname])
                branch_clauses.append(z3.And(*eqs))
            solver.add(z3.Or(*branch_clauses))
            for vname, vspec in state_specs.items():
                solver.add(*_domain_formula(state_vars[t + 1][vname], vspec))

        if not has_overflow_checks and not has_array_checks and not raw_invariants:
            raise LogosError("VACUOUS_SPEC_ERROR", "kernel declares no bounded integer variables, array accesses, or invariants")

        claims_list: list[dict[str, Any]] = []
        if has_overflow_checks:
            claims_list.append(claim("integer_overflow_free", REFUTED if not overflow_ok else UNKNOWN if timed_out else BOUNDED))
        if has_array_checks:
            claims_list.append(claim("array_bounds_safe", REFUTED if not array_ok else UNKNOWN if timed_out else BOUNDED))
        for inv in raw_invariants:
            inv_name = str(inv["name"])
            claims_list.append(claim(inv_name, REFUTED if not invariant_ok[inv_name] else UNKNOWN if timed_out else BOUNDED))

        status = worst(claims_list)
        return Outcome(
            status,
            bounds={"steps": raw_bound, "variables": len(state_specs), "transitions": len(raw_transitions)},
            claims=claims_list,
            counterexample=counterexample,
            error=("TIMEOUT", "z3 timed out during bounded symbolic discharge") if status == UNKNOWN else None,
            statistics={
                "steps_bound": raw_bound,
                "overflow_checked": has_overflow_checks,
                "array_bounds_checked": has_array_checks,
                "invariants": len(raw_invariants),
            },
            result={
                "discharged": status == BOUNDED,
                "violation": violation_detail,
            },
        )

    return issue(
        Subject(name, "smt", {"kernel": dict(kernel_spec), "bound": bound}),
        Backend("z3", z3.get_version_string(), None, "in-process"),
        _run,
    )
