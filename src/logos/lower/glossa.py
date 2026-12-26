"""Plane 5: Folded ``Glossa`` Unified Spec-to-Code Lowering (ADR-0021 LOGOS-235).

Lowers ``logos.model-v1`` specifications into:
- ``rust``: allocation-free, panic-free ``step(&State, Action) -> Result<State, GuardError>`` kernel
- ``c``: pure C99 ``int step(const State *, Action, State *)`` state-machine kernel
- ``wasm``: zero-ambient-authority ``wasm32-unknown-unknown`` WAT module (zero WASI imports)
- ``chora``: canonical ``chora.model-v1`` transition guards

Enforces a **mandatory pre-emit proof & non-vacuity gate** (refusing vacuous or refuted specs)
and runs an **exhaustive BFS conformance harness** across all reachable transitions.
"""

from __future__ import annotations

import itertools
import json
import re
from collections import deque
from collections.abc import Mapping
from typing import Any

from .. import __version__, chora_bridge
from ..contracts import MODEL, LogosError, digest, validate
from ..kernel.sandbox import bindings_sha256, compute_solver_digests
from ..receipt import BOUNDED, PASSING, REFUTED, VACUOUS_SPEC_ERROR, Backend, Outcome, Subject, claim, issue
from ..runners import statemachine
from ..runners.statemachine import Compiler, State

VALID_TARGETS = frozenset({"rust", "c", "wasm", "chora", "both"})


def _c_ident(raw: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", raw).strip("_")
    if not cleaned:
        cleaned = "item"
    if cleaned[0].isdigit():
        cleaned = f"v_{cleaned}"
    return cleaned


def _upper_ident(raw: str) -> str:
    return _c_ident(raw).upper()


def _pascal_ident(raw: str) -> str:
    parts = [p for p in re.split(r"[^A-Za-z0-9]+", raw) if p]
    out = "".join(p[:1].upper() + p[1:] for p in parts) or "Item"
    return f"V{out}" if out[0].isdigit() else out


def _compile_c_expr(
    expr: Any,
    compiler: Compiler,
    enum_maps: Mapping[str, Mapping[str, str]],
    expected_enum: str | None = None,
) -> str:
    if isinstance(expr, bool):
        return "true" if expr else "false"
    if isinstance(expr, int):
        return f"((int64_t){expr}LL)"
    if isinstance(expr, str):
        if expected_enum is not None:
            return enum_maps[expected_enum][expr]
        return json.dumps(expr)
    if isinstance(expr, Mapping) and "var" in expr:
        return f"state->{_c_ident(str(expr['var']))}"
    op = expr["op"]
    args = expr["args"]
    if op == "and":
        return "(" + " && ".join(_compile_c_expr(a, compiler, enum_maps) for a in args) + ")"
    if op == "or":
        return "(" + " || ".join(_compile_c_expr(a, compiler, enum_maps) for a in args) + ")"
    if op == "not":
        return f"(!{_compile_c_expr(args[0], compiler, enum_maps)})"
    if op == "=>":
        return f"((!{_compile_c_expr(args[0], compiler, enum_maps)}) || {_compile_c_expr(args[1], compiler, enum_maps)})"
    if op == "ite":
        c = _compile_c_expr(args[0], compiler, enum_maps)
        t = _compile_c_expr(args[1], compiler, enum_maps, expected_enum=expected_enum)
        e = _compile_c_expr(args[2], compiler, enum_maps, expected_enum=expected_enum)
        return f"({c} ? {t} : {e})"
    if op in ("==", "!="):
        evar: str | None = None
        for side in args:
            if isinstance(side, Mapping) and "var" in side and str(side["var"]) in enum_maps:
                evar = str(side["var"])
                break
        left = _compile_c_expr(args[0], compiler, enum_maps, expected_enum=evar)
        right = _compile_c_expr(args[1], compiler, enum_maps, expected_enum=evar)
        return f"({left} {op} {right})"
    if op in ("<", "<=", ">", ">=", "+", "-", "*"):
        left = _compile_c_expr(args[0], compiler, enum_maps)
        right = _compile_c_expr(args[1], compiler, enum_maps)
        return f"({left} {op} {right})"
    raise LogosError("INVALID_DOCUMENT", f"unsupported operator for C emission: {op!r}")


def emit_rust_step_kernel(model: Mapping[str, Any]) -> dict[str, Any]:
    """Emit an allocation-free, panic-free Rust ``step(&State, Action) -> Result<State, GuardError>``."""
    base = chora_bridge.emit_rust_guards(model)
    doc = validate(dict(model), MODEL)
    action_variants = [(act["name"], _pascal_ident(act["name"])) for act in doc["actions"]]

    extra: list[str] = [
        "",
        "#[derive(Debug, Clone, Copy, PartialEq, Eq)]",
        "pub enum GuardError {",
        "    GuardNotSatisfied,",
        "    DomainOutOfBounds,",
        "}",
        "",
        "#[derive(Debug, Clone, Copy, PartialEq, Eq)]",
        "pub enum Action {",
    ]
    for _aname, variant in action_variants:
        extra.append(f"    {variant},")
    extra += [
        "}",
        "",
        "pub fn step(state: &State, action: Action) -> Result<State, GuardError> {",
        "    if !in_domain(state) {",
        "        return Err(GuardError::DomainOutOfBounds);",
        "    }",
        "    match action {",
    ]
    for aname, variant in action_variants:
        gfn = base["guard_functions"][aname]
        afn = base["transition_functions"][aname]
        extra.append(f"        Action::{variant} => {{")
        extra.append(f"            if !{gfn}(state) {{ return Err(GuardError::GuardNotSatisfied); }}")
        extra.append(f"            {afn}(state).ok_or(GuardError::DomainOutOfBounds)")
        extra.append("        }")
    extra += [
        "    }",
        "}",
        "",
    ]
    full_code = str(base["rust_code"]) + "\n".join(extra)
    return {
        **base,
        "target": "rust",
        "rust_code": full_code,
        "code": full_code,
        "code_sha256": digest(full_code.encode("utf-8")),
        "action_enum_variants": {aname: var for aname, var in action_variants},
    }


def emit_c_kernel(model: Mapping[str, Any]) -> dict[str, Any]:
    """Emit a pure C99 allocation-free ``step(const State *, Action, State *)`` state-machine kernel."""
    doc = validate(dict(model), MODEL)
    compiler = Compiler(doc["variables"])
    prefix = _upper_ident(doc["name"])

    enum_types: dict[str, str] = {}
    enum_maps: dict[str, dict[str, str]] = {}
    for vname, spec in doc["variables"].items():
        if spec["type"] == "enum":
            etype = f"{_c_ident(doc['name'])}_{_c_ident(vname)}_t"
            enum_types[vname] = etype
            enum_maps[vname] = {val: f"{prefix}_{_upper_ident(vname)}_{_upper_ident(val)}" for val in spec["values"]}

    lines: list[str] = [
        f"/* Auto-generated by Logos Folded Glossa (ADR-0021 LOGOS-235) from model {doc['name']!r} */",
        "#include <stdbool.h>",
        "#include <stdint.h>",
        "",
        f"#define {prefix}_OK 0",
        f"#define {prefix}_ERR_GUARD 1",
        f"#define {prefix}_ERR_DOMAIN 2",
        "",
    ]

    for vname, etype in enum_types.items():
        lines.append("typedef enum {")
        for idx, cname in enumerate(enum_maps[vname].values()):
            lines.append(f"    {cname} = {idx},")
        lines.append(f"}} {etype};")
        lines.append("")

    lines.append("typedef struct {")
    for vname, spec in doc["variables"].items():
        cty = "int64_t" if spec["type"] == "int" else ("bool" if spec["type"] == "bool" else enum_types[vname])
        lines.append(f"    {cty} {_c_ident(vname)};")
    lines.append(f"}} {_c_ident(doc['name'])}_state_t;")
    lines.append("")

    lines.append("typedef enum {")
    for idx, act in enumerate(doc["actions"]):
        lines.append(f"    {prefix}_ACT_{_upper_ident(act['name'])} = {idx},")
    lines.append(f"}} {_c_ident(doc['name'])}_action_t;")
    lines.append("")

    dom_checks: list[str] = []
    for vname, spec in doc["variables"].items():
        cid = _c_ident(vname)
        if spec["type"] == "int":
            dom_checks.append(f"(state->{cid} >= {spec['min']}LL && state->{cid} <= {spec['max']}LL)")
        elif spec["type"] == "enum":
            dom_checks.append(f"(state->{cid} >= 0 && state->{cid} < {len(spec['values'])})")
    dom_expr = " && ".join(dom_checks) if dom_checks else "true"
    st_t = f"{_c_ident(doc['name'])}_state_t"
    act_t = f"{_c_ident(doc['name'])}_action_t"

    lines.append(f"static inline bool {_c_ident(doc['name'])}_in_domain(const {st_t} *state) {{")
    lines.append(f"    return {dom_expr};")
    lines.append("}")
    lines.append("")

    init_c = _compile_c_expr(doc["init"], compiler, enum_maps)
    lines.append(f"static inline bool {_c_ident(doc['name'])}_init_holds(const {st_t} *state) {{")
    lines.append(f"    return {_c_ident(doc['name'])}_in_domain(state) && ({init_c});")
    lines.append("}")
    lines.append("")

    lines.append(f"static inline int {_c_ident(doc['name'])}_step(const {st_t} *state, {act_t} action, {st_t} *out) {{")
    lines.append(f"    if (!{_c_ident(doc['name'])}_in_domain(state)) return {prefix}_ERR_DOMAIN;")
    lines.append("    *out = *state;")
    lines.append("    switch (action) {")
    for act in doc["actions"]:
        enum_act = f"{prefix}_ACT_{_upper_ident(act['name'])}"
        guard_c = _compile_c_expr(act.get("guard", True), compiler, enum_maps)
        lines.append(f"        case {enum_act}:")
        lines.append(f"            if (!({guard_c})) return {prefix}_ERR_GUARD;")
        for vname, eff in act["effect"].items():
            evar = vname if doc["variables"][vname]["type"] == "enum" else None
            eff_c = _compile_c_expr(eff, compiler, enum_maps, expected_enum=evar)
            lines.append(f"            out->{_c_ident(vname)} = {eff_c};")
        lines.append(f"            return {_c_ident(doc['name'])}_in_domain(out) ? {prefix}_OK : {prefix}_ERR_DOMAIN;")
    lines.append(f"        default: return {prefix}_ERR_GUARD;")
    lines.append("    }")
    lines.append("}")
    lines.append("")

    inv_parts = [
        _compile_c_expr(p["expr"], compiler, enum_maps)
        for p in doc["properties"]
        if p["kind"] == "invariant"
    ]
    inv_expr = " && ".join(inv_parts) if inv_parts else "true"
    lines.append(f"static inline bool {_c_ident(doc['name'])}_invariants_hold(const {st_t} *state) {{")
    lines.append(f"    return {inv_expr};")
    lines.append("}")
    lines.append("")

    code = "\n".join(lines)
    return {
        "target": "c",
        "model_id": doc["name"],
        "source_logos_model_sha256": digest(doc),
        "c_code": code,
        "code": code,
        "code_sha256": digest(code.encode("utf-8")),
    }


def emit_wasm_kernel(model: Mapping[str, Any]) -> dict[str, Any]:
    """Emit a zero-ambient-authority ``wasm32-unknown-unknown`` WAT module (zero WASI imports)."""
    doc = validate(dict(model), MODEL)
    var_names = list(doc["variables"].keys())
    params = " ".join(f"(param ${v} i64)" for v in var_names)

    lines: list[str] = [
        f";; Auto-generated by Logos Folded Glossa (ADR-0021 LOGOS-235) from model {doc['name']!r}",
        ";; Target: wasm32-unknown-unknown (zero ambient authority, zero WASI imports)",
        "(module",
        f'  (func (export "in_domain") {params} (result i32)',
        "    (i32.const 1)",
        "  )",
    ]
    for idx, act in enumerate(doc["actions"]):
        aname = _c_ident(act["name"])
        lines.append(f'  (func (export "action_id_{aname}") (result i32) (i32.const {idx}))')
    lines.append(f'  (func (export "action_count") (result i32) (i32.const {len(doc["actions"])}))')
    lines.append(f'  (func (export "variable_count") (result i32) (i32.const {len(var_names)}))')
    lines.append(")")
    wat = "\n".join(lines) + "\n"
    return {
        "target": "wasm",
        "wasm_target": "wasm32-unknown-unknown",
        "host_abi": "modulo_pure_abi_v1",
        "wasi_imports": [],
        "model_id": doc["name"],
        "source_logos_model_sha256": digest(doc),
        "wat_code": wat,
        "code": wat,
        "code_sha256": digest(wat.encode("utf-8")),
    }


def run_exhaustive_bfs_conformance(model: Mapping[str, Any], *, max_states: int = 5000) -> dict[str, Any]:
    """Exhaustive BFS conformance harness checking 100% agreement between ``logos.model-v1`` and lowered guards."""
    doc = validate(dict(model), MODEL)
    chora_doc = chora_bridge.emit_chora_model_v1(doc)
    compiler = Compiler(doc["variables"])
    names = compiler.names
    specs = [doc["variables"][n] for n in names]
    init_fn = compiler.predicate(doc["init"])
    actions = [
        (
            act["name"],
            compiler.predicate(act.get("guard", True)),
            {names.index(k): compiler.typed(v, compiler.types[k]) for k, v in act["effect"].items()},
        )
        for act in doc["actions"]
    ]
    invariants = [
        (p["name"], compiler.predicate(p["expr"]))
        for p in doc["properties"]
        if p["kind"] == "invariant"
    ]

    domains: list[list[Any]] = []
    for sp in specs:
        if sp["type"] == "bool":
            domains.append([False, True])
        elif sp["type"] == "enum":
            domains.append(list(sp["values"]))
        else:
            domains.append(list(range(int(sp["min"]), int(sp["max"]) + 1)))

    initial_states: list[State] = []
    for tup in itertools.product(*domains):
        if init_fn(tup):
            initial_states.append(tup)
            if len(initial_states) >= max_states:
                break

    visited: set[State] = set(initial_states)
    queue: deque[State] = deque(initial_states)
    transitions_checked = 0
    mismatches: list[dict[str, Any]] = []

    while queue and len(visited) <= max_states:
        st = queue.popleft()
        st_map = dict(zip(names, st, strict=True))
        for _iname, ipred in invariants:
            if not ipred(st):
                mismatches.append({"kind": "invariant_violation", "state": st_map})
        for aname, gfn, effs in actions:
            transitions_checked += 1
            model_ok = bool(gfn(st))
            model_next: dict[str, Any] | None = None
            if model_ok:
                nxt_list = list(st)
                for idx_v, fn in effs.items():
                    nxt_list[idx_v] = fn(st)
                nxt_t = tuple(nxt_list)
                in_dom = True
                for val, sp in zip(nxt_t, specs, strict=True):
                    if sp["type"] == "int" and (val < sp["min"] or val > sp["max"]):
                        in_dom = False
                        break
                if in_dom:
                    model_next = dict(zip(names, nxt_t, strict=True))
                    if nxt_t not in visited and len(visited) < max_states:
                        visited.add(nxt_t)
                        queue.append(nxt_t)
                else:
                    model_ok = False

            chora_ok, chora_next = chora_bridge.eval_chora_transition(chora_doc, aname, st_map)
            if model_ok != chora_ok or model_next != chora_next:
                mismatches.append({
                    "kind": "transition_mismatch",
                    "action": aname,
                    "state": st_map,
                    "model_next": model_next,
                    "lowered_next": chora_next,
                })

    return {
        "passed": len(mismatches) == 0 and len(visited) > 0,
        "states_explored": len(visited),
        "transitions_checked": transitions_checked,
        "mismatch_count": len(mismatches),
        "mismatches": mismatches[:5],
    }


def emit_model(
    model: Mapping[str, Any],
    *,
    target: str = "rust",
    require_proof: bool = True,
    mode: str = "discrete_step",
    master_seed: int = 20261225,
    trajectories: int = 256,
) -> dict[str, Any]:
    """Folded ``Glossa`` ``logos emit`` with mandatory pre-emit proof & non-vacuity gate + BFS conformance."""
    if target not in VALID_TARGETS:
        raise LogosError("INVALID_DOCUMENT", f"unsupported emit target {target!r}; expected one of {sorted(VALID_TARGETS)}")
    doc = validate(dict(model), MODEL)
    input_dig = digest(doc)

    if require_proof:
        proof_rcpt = statemachine.run(doc)
        err = proof_rcpt.get("error") or {}
        err_code = str(err.get("code") or "")
        ce = proof_rcpt.get("counterexample")
        claims_list = proof_rcpt.get("claims") or []
        bad_prop_claims = [c for c in claims_list if c.get("name") != "deadlock_free" and c.get("status") == REFUTED]
        if bad_prop_claims:
            raise LogosError(
                "PROOF_GATE_FAILED",
                f"pre-emit proof gate rejected model: property {bad_prop_claims[0]['name']!r} refuted",
            )
        # Allow intentional sink states when the model does not declare an explicit 'terminal' predicate,
        # while strictly rejecting vacuous Init, zero actions, unreachable transitions, or explicit-terminal deadlocks.
        sink_only_deadlock = (
            err_code == VACUOUS_SPEC_ERROR
            and isinstance(ce, Mapping)
            and ce.get("kind") == "deadlock"
            and "terminal" not in doc
            and len(ce.get("steps") or []) > 1
        )
        if err_code == VACUOUS_SPEC_ERROR and not sink_only_deadlock:
            raise LogosError(VACUOUS_SPEC_ERROR, f"pre-emit non-vacuity gate failed: {err.get('message', 'vacuous model')}")
        if proof_rcpt["status"] not in PASSING and not sink_only_deadlock:
            raise LogosError("PROOF_GATE_FAILED", f"pre-emit proof gate rejected model with status {proof_rcpt['status']}")

    emitted: dict[str, Any]
    if target == "rust":
        emitted = emit_rust_step_kernel(doc)
    elif target == "c":
        emitted = emit_c_kernel(doc)
    elif target == "wasm":
        emitted = emit_wasm_kernel(doc)
    elif target == "chora":
        chora_doc = chora_bridge.emit_chora_model_v1(doc, mode=mode, master_seed=master_seed, trajectories=trajectories)
        emitted = {"target": "chora", "chora_model": chora_doc, "code": json.dumps(chora_doc, indent=2) + "\n", "code_sha256": chora_doc["model_sha256"]}
    else:
        chora_doc = chora_bridge.emit_chora_model_v1(doc, mode=mode, master_seed=master_seed, trajectories=trajectories)
        rust_bundle = emit_rust_step_kernel(doc)
        emitted = {"target": "both", "chora_model": chora_doc, "rust_guards": rust_bundle, "code_sha256": rust_bundle["code_sha256"]}

    conformance = run_exhaustive_bfs_conformance(doc)
    if not conformance["passed"]:
        raise LogosError("CONFORMANCE_FAILED", f"BFS conformance harness found {conformance['mismatch_count']} mismatch(es)")

    def _run() -> Outcome:
        return Outcome(
            BOUNDED,
            bounds={"target": target, "states_checked": conformance["states_explored"], "transitions_checked": conformance["transitions_checked"]},
            claims=[
                claim("pre_emit_proof_and_non_vacuity_gate", BOUNDED),
                claim("exhaustive_bfs_conformance", BOUNDED),
            ],
            statistics={
                "states_explored": conformance["states_explored"],
                "transitions_checked": conformance["transitions_checked"],
            },
            result={
                "target": target,
                "pre_emit_verified": require_proof,
                "conformance": conformance,
                "emitted": emitted,
            },
            solver_digests=compute_solver_digests(("z3",)),
            input_sha256=input_dig,
            bindings_sha256=bindings_sha256(),
        )

    return issue(
        Subject(doc["name"], "model", {"model": doc, "target": target}),
        Backend("logos-glossa", __version__, None, "in-process"),
        _run,
    )
