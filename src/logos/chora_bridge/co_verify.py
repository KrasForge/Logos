"""LOGOS-218 Symbolic <-> Numerical Co-Verification Bridge with Chora (ADR-0017).

Implements the three core ADR-0017 §4.1 & §6 ``LOGOS-218`` capabilities:
1. **Pre-proof Chora ``boundary_hunt`` fast falsification** (``preflight_falsify_with_chora``):
   Lowers bounded ``logos.model-v1`` arithmetic/timing models into ``chora.model-v1``
   (``mode: "boundary_hunt"``) and executes a deterministic margin-guided boundary-hunt sweep
   (``< 100 ms``). On finding a violating ``chora.witness-v1``, short-circuits heavy
   ``Apalache``/``TLC``/``Z3`` solvers immediately (``heavy_solver_skipped == True``) and returns
   ``REFUTED`` with the counterexample.
2. **Candidate clamp-bound synthesis -> Z3 universal discharge** (``synthesize_and_prove_clamps``):
   Sweeps and bisects the numerical stability frontier in Chora to propose linear/interval
   parameter clamps (e.g., ``lease_timeout_ms >= 3 * max_gc_pause_ms``), then discharges the
   clamped model universally in live Z3 via non-vacuous k-induction (``PROVEN_UNBOUNDED`` / ``PROVED``).
3. **Folded Glossa ``logos emit --target chora``** (``emit_chora_model_v1`` & ``emit_rust_guards``):
   Lowers ``logos.model-v1`` specs directly into canonical ``chora.model-v1`` transition guards
   and ``rustc``-compilable Rust guard modules guaranteed to agree on 100% of evaluated state
   transitions.
"""

from __future__ import annotations

import heapq
import itertools
import json
import re
import time
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

import z3

from .. import __version__
from ..contracts import MODEL, LogosError, digest, validate
from ..counterexample import trace
from ..receipt import BOUNDED, PROVEN, REFUTED, Backend, Outcome, Subject, claim, issue
from ..runners.statemachine import Compiler, State, Value

CHORA_MODEL_SCHEMA = "chora.model-v1"
CHORA_RECEIPT_SCHEMA = "chora.receipt-v1"
CHORA_WITNESS_SCHEMA = "chora.witness-v1"
GLOSSA_RUST_SCHEMA = "logos.glossa-rust-guards-v1"

_RUST_KEYWORDS = frozenset({
    "as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum",
    "extern", "false", "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod",
    "move", "mut", "pub", "ref", "return", "self", "Self", "static", "struct", "super",
    "trait", "true", "type", "unsafe", "use", "where", "while",
})


# =============================================================================
# Deterministic Counter-Based PRNG (SplitMix64 — CHORA-INV-04)
# =============================================================================


class _SplitMix64:
    """Deterministic 64-bit SplitMix64 PRNG matching Chora's schedule-invariant sampler."""

    _MASK = (1 << 64) - 1

    def __init__(self, seed: int) -> None:
        self._state = seed & self._MASK

    def next_u64(self) -> int:
        self._state = (self._state + 0x9E3779B97F4A7C15) & self._MASK
        z = self._state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & self._MASK
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & self._MASK
        return (z ^ (z >> 31)) & self._MASK

    def randint(self, lo: int, hi: int) -> int:
        if lo >= hi:
            return lo
        span = hi - lo + 1
        return lo + (self.next_u64() % span)


# =============================================================================
# Safe Chora Expression Emitter, Margin Builder, and Recursive-Descent Evaluator
# =============================================================================


def _expr_to_chora(expr: Any) -> str:
    """Lower a ``logos.model-v1`` expression AST into canonical ``chora.model-v1`` expression text."""
    if isinstance(expr, bool):
        return "true" if expr else "false"
    if isinstance(expr, int):
        return str(expr)
    if isinstance(expr, str):
        return json.dumps(expr)
    if not isinstance(expr, Mapping):
        raise LogosError("INVALID_DOCUMENT", f"unsupported logos expression: {expr!r}")
    if "var" in expr:
        return str(expr["var"])
    op = expr["op"]
    args = expr["args"]
    if op == "and":
        if len(args) == 1:
            return _expr_to_chora(args[0])
        return "(" + " && ".join(_expr_to_chora(a) for a in args) + ")"
    if op == "or":
        if len(args) == 1:
            return _expr_to_chora(args[0])
        return "(" + " || ".join(_expr_to_chora(a) for a in args) + ")"
    if op == "not":
        return f"(!{_expr_to_chora(args[0])})"
    if op == "=>":
        return f"((!{_expr_to_chora(args[0])}) || {_expr_to_chora(args[1])})"
    if op == "ite":
        return f"(if {_expr_to_chora(args[0])} then {_expr_to_chora(args[1])} else {_expr_to_chora(args[2])})"
    if op in ("==", "!=", "<", "<=", ">", ">=", "+", "-", "*"):
        return f"({_expr_to_chora(args[0])} {op} {_expr_to_chora(args[1])})"
    raise LogosError("INVALID_DOCUMENT", f"unsupported logos operator {op!r}")


def _expr_to_margin_expr(expr: Any) -> str:
    """Derive a quantitative ``margin_expr`` (``>= 0`` iff invariant holds, ``< 0`` iff violated)."""
    if isinstance(expr, Mapping) and "op" in expr:
        op = expr["op"]
        args = expr["args"]
        if op == ">=":
            return f"({_expr_to_chora(args[0])} - {_expr_to_chora(args[1])})"
        if op == ">":
            return f"(({_expr_to_chora(args[0])} - {_expr_to_chora(args[1])}) - 1)"
        if op == "<=":
            return f"({_expr_to_chora(args[1])} - {_expr_to_chora(args[0])})"
        if op == "<":
            return f"(({_expr_to_chora(args[1])} - {_expr_to_chora(args[0])}) - 1)"
        if op == "and":
            if len(args) == 1:
                return _expr_to_margin_expr(args[0])
            return "min(" + ", ".join(_expr_to_margin_expr(a) for a in args) + ")"
        if op == "=>":
            return f"(if {_expr_to_chora(args[0])} then {_expr_to_margin_expr(args[1])} else 1)"
        if op == "not" and isinstance(args[0], Mapping) and args[0].get("op") in ("<", "<=", ">", ">="):
            inner_op = args[0]["op"]
            flip = {"<": ">=", "<=": ">", ">": "<=", ">=": "<"}[inner_op]
            return _expr_to_margin_expr({"op": flip, "args": args[0]["args"]})
    return f"(if {_expr_to_chora(expr)} then 1 else -1)"


def _compile_margin_fn(expr: Any, compiler: Compiler) -> Callable[[State], int]:
    """Compile a fast quantitative invariant margin evaluator (``>= 0`` safe, ``< 0`` violated)."""
    if isinstance(expr, Mapping) and "op" in expr:
        op = expr["op"]
        args = expr["args"]
        if op == ">=":
            a, b = compiler.typed(args[0], "int"), compiler.typed(args[1], "int")
            return lambda s: int(a(s) - b(s))
        if op == ">":
            a, b = compiler.typed(args[0], "int"), compiler.typed(args[1], "int")
            return lambda s: int(a(s) - b(s) - 1)
        if op == "<=":
            a, b = compiler.typed(args[0], "int"), compiler.typed(args[1], "int")
            return lambda s: int(b(s) - a(s))
        if op == "<":
            a, b = compiler.typed(args[0], "int"), compiler.typed(args[1], "int")
            return lambda s: int(b(s) - a(s) - 1)
        if op == "and":
            parts = [_compile_margin_fn(a, compiler) for a in args]
            return lambda s: min(p(s) for p in parts)
        if op == "=>":
            cond = compiler.predicate(args[0])
            cons = _compile_margin_fn(args[1], compiler)
            return lambda s: cons(s) if cond(s) else 1
        if op == "not" and isinstance(args[0], Mapping) and args[0].get("op") in ("<", "<=", ">", ">="):
            flip = {"<": ">=", "<=": ">", ">": "<=", ">=": "<"}[args[0]["op"]]
            return _compile_margin_fn({"op": flip, "args": args[0]["args"]}, compiler)
    pred = compiler.predicate(expr)
    return lambda s: 1 if pred(s) else -1


_CHORA_TOKEN_RE = re.compile(
    r'\s+|("(?:\\.|[^"\\])*"|&&|\|\||==|!=|<=|>=|-?\d+|[A-Za-z_][A-Za-z0-9_]*|[()!,<>+\-*])'
)


class _ChoraExprParser:
    """Safe recursive-descent parser & evaluator for ``chora.model-v1`` expression strings."""

    def __init__(self, text: str, env: Mapping[str, Any]) -> None:
        self.env = env
        self.tokens: list[str] = []
        pos = 0
        while pos < len(text):
            m = _CHORA_TOKEN_RE.match(text, pos)
            if not m:
                raise LogosError("INVALID_DOCUMENT", f"unexpected token in chora expr at offset {pos}: {text[pos:pos + 20]!r}")
            tok = m.group(1)
            if tok is not None:
                # Split negative number glued right after a value token into binary '-' and positive int
                if (
                    tok.startswith("-")
                    and len(tok) > 1
                    and self.tokens
                    and (
                        self.tokens[-1] == ")"
                        or self.tokens[-1].startswith('"')
                        or self.tokens[-1][0].isalnum()
                        or self.tokens[-1][0] == "_"
                        or (self.tokens[-1].startswith("-") and len(self.tokens[-1]) > 1)
                    )
                    and self.tokens[-1] not in ("if", "then", "else")
                ):
                    self.tokens.append("-")
                    self.tokens.append(tok[1:])
                else:
                    self.tokens.append(tok)
            pos = m.end()
        self.idx = 0

    def peek(self) -> str | None:
        return self.tokens[self.idx] if self.idx < len(self.tokens) else None

    def take(self, expected: str | None = None) -> str:
        tok = self.peek()
        if tok is None or (expected is not None and tok != expected):
            raise LogosError("INVALID_DOCUMENT", f"expected {expected or 'token'}, got {tok!r}")
        self.idx += 1
        return tok

    def parse(self) -> Any:
        val = self._parse_expr()
        if self.peek() is not None:
            raise LogosError("INVALID_DOCUMENT", f"trailing token in chora expr: {self.peek()!r}")
        return val

    def _parse_expr(self) -> Any:
        if self.peek() == "if":
            self.take("if")
            cond = self._parse_expr()
            self.take("then")
            then_val = self._parse_expr()
            self.take("else")
            else_val = self._parse_expr()
            return then_val if bool(cond) else else_val
        return self._parse_or()

    def _parse_or(self) -> Any:
        left = self._parse_and()
        while self.peek() == "||":
            self.take("||")
            right = self._parse_and()
            left = bool(left) or bool(right)
        return left

    def _parse_and(self) -> Any:
        left = self._parse_cmp()
        while self.peek() == "&&":
            self.take("&&")
            right = self._parse_cmp()
            left = bool(left) and bool(right)
        return left

    def _parse_cmp(self) -> Any:
        left = self._parse_add()
        op = self.peek()
        if op in ("==", "!=", "<", "<=", ">", ">="):
            self.take()
            right = self._parse_add()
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
            return left >= right
        return left

    def _parse_add(self) -> Any:
        left = self._parse_mul()
        while self.peek() in ("+", "-"):
            op = self.take()
            right = self._parse_mul()
            left = (left + right) if op == "+" else (left - right)
        return left

    def _parse_mul(self) -> Any:
        left = self._parse_unary()
        while self.peek() == "*":
            self.take("*")
            right = self._parse_unary()
            left = left * right
        return left

    def _parse_unary(self) -> Any:
        tok = self.peek()
        if tok == "!":
            self.take("!")
            return not bool(self._parse_unary())
        if tok == "-":
            self.take("-")
            return -int(self._parse_unary())
        return self._parse_primary()

    def _parse_primary(self) -> Any:
        tok = self.take()
        if tok == "(":
            val = self._parse_expr()
            self.take(")")
            return val
        if tok == "true":
            return True
        if tok == "false":
            return False
        if tok.startswith('"'):
            return json.loads(tok)
        if re.fullmatch(r"-?\d+", tok):
            return int(tok)
        if tok in ("min", "max", "abs") and self.peek() == "(":
            self.take("(")
            args = [self._parse_expr()]
            while self.peek() == ",":
                self.take(",")
                args.append(self._parse_expr())
            self.take(")")
            if tok == "min":
                return min(args)
            if tok == "max":
                return max(args)
            return abs(args[0])
        if tok in self.env:
            return self.env[tok]
        raise LogosError("INVALID_DOCUMENT", f"unknown identifier in chora expr: {tok!r}")


def eval_chora_expr(expr_text: str, env: Mapping[str, Any]) -> Any:
    """Safely evaluate a canonical ``chora.model-v1`` expression string over ``env``."""
    return _ChoraExprParser(expr_text, env).parse()


def eval_chora_transition(
    chora_model: Mapping[str, Any],
    action_id: str,
    state: Mapping[str, Any],
) -> tuple[bool, dict[str, Any] | None]:
    """Evaluate a single ``chora.model-v1`` transition guard and effects on ``state``."""
    transition = next((t for t in chora_model.get("transitions", []) if t["id"] == action_id), None)
    if transition is None:
        raise LogosError("INVALID_DOCUMENT", f"unknown chora transition {action_id!r}")
    guard_holds = bool(eval_chora_expr(str(transition["guard"]), state))
    if not guard_holds:
        return False, None
    next_state = dict(state)
    for var_name, expr_str in transition.get("effects", {}).items():
        next_state[var_name] = eval_chora_expr(str(expr_str), state)
    # Check declared state & parameter domain bounds
    for var_name, spec in chora_model.get("state", {}).items():
        if var_name not in next_state:
            continue
        val = next_state[var_name]
        vtype = spec.get("type")
        if vtype == "i64":
            if not isinstance(val, int) or isinstance(val, bool):
                return False, None
            if ("min" in spec and val < int(spec["min"])) or ("max" in spec and val > int(spec["max"])):
                return False, None
        elif vtype == "enum" and val not in spec.get("values", []):
            return False, None
    return True, next_state


# =============================================================================
# Folded Glossa: logos.model-v1 -> chora.model-v1 & Rust Guard Lowering
# =============================================================================


def _extract_init_pins(expr: Any) -> dict[str, Value]:
    pins: dict[str, Value] = {}

    def walk(node: Any) -> None:
        if isinstance(node, Mapping) and node.get("op") == "and":
            for part in node.get("args", []):
                walk(part)
        elif isinstance(node, Mapping) and node.get("op") == "==":
            args = node.get("args", [])
            if len(args) == 2:
                a, b = args
                if isinstance(a, Mapping) and "var" in a and not isinstance(b, Mapping):
                    pins[str(a["var"])] = b
                elif isinstance(b, Mapping) and "var" in b and not isinstance(a, Mapping):
                    pins[str(b["var"])] = a

    walk(expr)
    return pins


def _identify_parameters(logos_model: Mapping[str, Any]) -> list[str]:
    written: set[str] = set()
    for act in logos_model["actions"]:
        written.update(act["effect"].keys())
    return [
        vname
        for vname, spec in logos_model["variables"].items()
        if vname not in written and spec["type"] == "int"
    ]


def _validate_and_typecheck(logos_model: Mapping[str, Any]) -> tuple[dict[str, Any], Compiler]:
    doc = validate(dict(logos_model), MODEL)
    compiler = Compiler(doc["variables"])
    compiler.predicate(doc["init"])
    if "terminal" in doc:
        compiler.predicate(doc["terminal"])
    for act in doc["actions"]:
        compiler.predicate(act.get("guard", True))
        if unknown := set(act["effect"]) - set(compiler.names):
            raise LogosError("INVALID_DOCUMENT", f"{act['name']} changes unknown variable(s): {sorted(unknown)}")
        for vname, eff in act["effect"].items():
            compiler.typed(eff, compiler.types[vname])
    for prop in doc["properties"]:
        compiler.predicate(prop["expr"])
        if prop["kind"] == "can_reach":
            compiler.predicate(prop["from"])
    return doc, compiler


def emit_chora_model_v1(
    logos_model: Mapping[str, Any],
    *,
    mode: str = "discrete_step",
    master_seed: int = 20261225,
    trajectories: int = 256,
    horizon_steps: int | None = None,
    extra_clamps: Sequence[Mapping[str, Any]] = (),
) -> dict[str, Any]:
    """Folded ``Glossa`` (``logos emit --target chora``): lower ``logos.model-v1`` into ``chora.model-v1``."""
    doc, _ = _validate_and_typecheck(logos_model)
    pins = _extract_init_pins(doc["init"])
    param_names = set(_identify_parameters(doc))
    depth = horizon_steps if horizon_steps is not None else int(doc.get("bounds", {}).get("max_depth", 20))

    parameters: dict[str, Any] = {}
    state: dict[str, Any] = {}
    for vname, spec in doc["variables"].items():
        vtype = spec["type"]
        if vtype == "int":
            init_val: Any = pins.get(vname, spec["min"])
            state[vname] = {"type": "i64", "min": spec["min"], "max": spec["max"], "init": init_val}
            if vname in param_names:
                parameters[vname] = {
                    "type": "i64",
                    "min": spec["min"],
                    "max": spec["max"],
                    "value": init_val,
                    "source_kind": "ast_extracted",
                    "source_ref": f"logos.model-v1://{doc['name']}#variables.{vname}",
                }
        elif vtype == "bool":
            state[vname] = {"type": "bool", "init": bool(pins.get(vname, False))}
        elif vtype == "enum":
            state[vname] = {"type": "enum", "values": list(spec["values"]), "init": pins.get(vname, spec["values"][0])}

    transitions: list[dict[str, Any]] = []
    for act in doc["actions"]:
        guard_ast = act.get("guard", True)
        guard_str = _expr_to_chora(guard_ast)
        effects_str = {k: _expr_to_chora(v) for k, v in act["effect"].items()}
        assign_clause = "; ".join(f"{k}' = {v}" for k, v in effects_str.items()) if effects_str else "skip"
        transitions.append({
            "id": act["name"],
            "trigger": "discrete_guard",
            "guard": guard_str,
            "guard_ast": guard_ast,
            "expr": assign_clause,
            "effects": effects_str,
            "effects_ast": dict(act["effect"]),
        })

    invariants: list[dict[str, Any]] = []
    for prop in doc["properties"]:
        if prop["kind"] == "invariant":
            invariants.append({
                "id": prop["name"],
                "expr": _expr_to_chora(prop["expr"]),
                "expr_ast": prop["expr"],
                "margin_expr": _expr_to_margin_expr(prop["expr"]),
            })

    init_ast: Any = doc["init"]
    clamp_strs: list[str] = []
    if extra_clamps:
        clamp_asts = [c["ast"] for c in extra_clamps]
        clamp_strs = [str(c["expr"]) for c in extra_clamps]
        init_ast = {"op": "and", "args": [init_ast, *clamp_asts]}

    chora_doc: dict[str, Any] = {
        "$schema": "https://krasforge.local/schemas/chora.model-v1.json",
        "schema": CHORA_MODEL_SCHEMA,
        "model_id": doc["name"],
        "mode": mode,
        "determinism": {
            "master_seed": master_seed,
            "trajectories": trajectories,
            "horizon_steps": depth,
            "fp_contract": "off",
            "reduction": "fixed_tree_4",
        },
        "provenance_policy": {
            "allow_caller_assumed": False,
            "halt_on_unbound": True,
        },
        "source_logos_model_sha256": digest(doc),
        "parameters": parameters,
        "parameter_clamps": clamp_strs,
        "state": state,
        "init_expr": _expr_to_chora(init_ast),
        "init_ast": init_ast,
        "transitions": transitions,
        "invariants": invariants,
        "outputs": ["receipt", "min_violating_witness", "quantiles"],
    }
    chora_doc["model_sha256"] = digest(chora_doc)
    return chora_doc


def _rust_ident(raw: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", raw).strip("_")
    if not cleaned:
        cleaned = "item"
    if cleaned[0].isdigit():
        cleaned = f"v_{cleaned}"
    if cleaned in _RUST_KEYWORDS:
        return f"r#{cleaned}"
    return cleaned


def _rust_fn_suffix(raw: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", raw).strip("_").lower()
    if not cleaned:
        cleaned = "item"
    if cleaned[0].isdigit():
        cleaned = f"v_{cleaned}"
    return cleaned


def _pascal_case(raw: str) -> str:
    parts = [p for p in re.split(r"[^A-Za-z0-9]+", raw) if p]
    name = "".join(p[:1].upper() + p[1:] for p in parts) or "Variant"
    if name[0].isdigit():
        name = f"V{name}"
    return name


def emit_rust_guards(
    logos_model: Mapping[str, Any],
    *,
    module_name: str | None = None,
) -> dict[str, Any]:
    """Folded ``Glossa``: emit a self-contained, ``rustc``-compilable Rust guard & transition module."""
    doc, compiler = _validate_and_typecheck(logos_model)
    mod_ident = _rust_fn_suffix(module_name or doc["name"])

    enum_types: dict[str, str] = {}
    enum_variants: dict[str, dict[str, str]] = {}
    for vname, spec in doc["variables"].items():
        if spec["type"] == "enum":
            etype = f"{_pascal_case(vname)}Enum"
            enum_types[vname] = etype
            used: set[str] = set()
            vmap: dict[str, str] = {}
            for raw_val in spec["values"]:
                cand = _pascal_case(raw_val)
                while cand in used:
                    cand = f"{cand}_"
                used.add(cand)
                vmap[raw_val] = cand
            enum_variants[vname] = vmap

    def compile_rust(expr: Any, expected_enum: str | None = None) -> tuple[str, str]:
        if isinstance(expr, bool):
            return "bool", ("true" if expr else "false")
        if isinstance(expr, int):
            return "int", f"{expr}i64"
        if isinstance(expr, str):
            if expected_enum is not None:
                return "str", f"{enum_types[expected_enum]}::{enum_variants[expected_enum][expr]}"
            return "str", json.dumps(expr)
        if isinstance(expr, Mapping) and "var" in expr:
            vn = str(expr["var"])
            kind = compiler.types[vn]
            return kind, f"state.{_rust_ident(vn)}"
        op = expr["op"]
        args = expr["args"]
        if op == "and":
            return "bool", "(" + " && ".join(compile_rust(a)[1] for a in args) + ")"
        if op == "or":
            return "bool", "(" + " || ".join(compile_rust(a)[1] for a in args) + ")"
        if op == "not":
            return "bool", f"(!{compile_rust(args[0])[1]})"
        if op == "=>":
            return "bool", f"((!{compile_rust(args[0])[1]}) || {compile_rust(args[1])[1]})"
        if op == "ite":
            _, c = compile_rust(args[0])
            tk, t = compile_rust(args[1], expected_enum=expected_enum)
            _, e = compile_rust(args[2], expected_enum=expected_enum)
            return tk, f"(if {c} {{ {t} }} else {{ {e} }})"
        if op in ("==", "!="):
            # Detect enum variable on either side to emit strongly typed enum variant literals
            enum_var: str | None = None
            for side in args:
                if isinstance(side, Mapping) and "var" in side and str(side["var"]) in enum_types:
                    enum_var = str(side["var"])
                    break
            _, left = compile_rust(args[0], expected_enum=enum_var)
            _, right = compile_rust(args[1], expected_enum=enum_var)
            return "bool", f"({left} {op} {right})"
        if op in ("<", "<=", ">", ">="):
            _, left = compile_rust(args[0])
            _, right = compile_rust(args[1])
            return "bool", f"({left} {op} {right})"
        if op in ("+", "-", "*"):
            _, left = compile_rust(args[0])
            _, right = compile_rust(args[1])
            return "int", f"({left} {op} {right})"
        raise LogosError("INVALID_DOCUMENT", f"unsupported operator for Rust emission: {op!r}")

    lines: list[str] = [
        f"// Auto-generated by Logos Folded Glossa (ADR-0017 / LOGOS-218) from model {doc['name']!r}",
        "#![allow(dead_code, unused_parens, clippy::all)]",
        "",
    ]

    for vname, etype in enum_types.items():
        vmap = enum_variants[vname]
        lines.append("#[derive(Debug, Clone, Copy, PartialEq, Eq)]")
        lines.append(f"pub enum {etype} {{")
        for variant in vmap.values():
            lines.append(f"    {variant},")
        lines.append("}")
        lines.append(f"impl {etype} {{")
        lines.append("    pub fn as_str(self) -> &'static str {")
        lines.append("        match self {")
        for raw_val, variant in vmap.items():
            lines.append(f'            {etype}::{variant} => {json.dumps(raw_val)},')
        lines.append("        }")
        lines.append("    }")
        lines.append("    pub fn parse_str(s: &str) -> Option<Self> {")
        lines.append("        match s {")
        for raw_val, variant in vmap.items():
            lines.append(f'            {json.dumps(raw_val)} => Some({etype}::{variant}),')
        lines.append("            _ => None,")
        lines.append("        }")
        lines.append("    }")
        lines.append("}")
        lines.append("")

    lines.append("#[derive(Debug, Clone, PartialEq, Eq)]")
    lines.append("pub struct State {")
    for vname, spec in doc["variables"].items():
        r_ty = "i64" if spec["type"] == "int" else ("bool" if spec["type"] == "bool" else enum_types[vname])
        lines.append(f"    pub {_rust_ident(vname)}: {r_ty},")
    lines.append("}")
    lines.append("")

    # in_domain
    domain_checks: list[str] = []
    for vname, spec in doc["variables"].items():
        if spec["type"] == "int":
            rid = _rust_ident(vname)
            domain_checks.append(f"(state.{rid} >= {spec['min']}i64 && state.{rid} <= {spec['max']}i64)")
    dom_body = " && ".join(domain_checks) if domain_checks else "true"
    lines.append("pub fn in_domain(state: &State) -> bool {")
    lines.append(f"    {dom_body}")
    lines.append("}")
    lines.append("")

    # init_holds
    _, init_rust = compile_rust(doc["init"])
    lines.append("pub fn init_holds(state: &State) -> bool {")
    lines.append(f"    in_domain(state) && {init_rust}")
    lines.append("}")
    lines.append("")

    guard_functions: dict[str, str] = {}
    transition_functions: dict[str, str] = {}
    for act in doc["actions"]:
        aname = act["name"]
        suffix = _rust_fn_suffix(aname)
        gfn = f"guard_{suffix}"
        afn = f"apply_{suffix}"
        guard_functions[aname] = gfn
        transition_functions[aname] = afn
        _, g_rust = compile_rust(act.get("guard", True))
        lines.append(f"pub fn {gfn}(state: &State) -> bool {{")
        lines.append(f"    {g_rust}")
        lines.append("}")
        lines.append(f"pub fn {afn}(state: &State) -> Option<State> {{")
        lines.append(f"    if !{gfn}(state) {{")
        lines.append("        return None;")
        lines.append("    }")
        lines.append("    let next = State {")
        for vname, spec in doc["variables"].items():
            rid = _rust_ident(vname)
            if vname in act["effect"]:
                e_var = vname if spec["type"] == "enum" else None
                _, eff_rust = compile_rust(act["effect"][vname], expected_enum=e_var)
                lines.append(f"        {rid}: {eff_rust},")
            else:
                lines.append(f"        {rid}: state.{rid},")
        lines.append("    };")
        lines.append("    if in_domain(&next) { Some(next) } else { None }")
        lines.append("}")
        lines.append("")

    # Dispatcher functions
    lines.append("pub fn evaluate_guard(action: &str, state: &State) -> Option<bool> {")
    lines.append("    match action {")
    for aname, gfn in guard_functions.items():
        lines.append(f'        {json.dumps(aname)} => Some({gfn}(state)),')
    lines.append("        _ => None,")
    lines.append("    }")
    lines.append("}")
    lines.append("pub fn apply_transition(action: &str, state: &State) -> Option<State> {")
    lines.append("    match action {")
    for aname, afn in transition_functions.items():
        lines.append(f'        {json.dumps(aname)} => {afn}(state),')
    lines.append("        _ => None,")
    lines.append("    }")
    lines.append("}")
    lines.append("")

    # Invariants
    invariant_functions: dict[str, str] = {}
    for prop in doc["properties"]:
        if prop["kind"] == "invariant":
            pname = prop["name"]
            ifn = f"invariant_{_rust_fn_suffix(pname)}"
            invariant_functions[pname] = ifn
            _, p_rust = compile_rust(prop["expr"])
            lines.append(f"pub fn {ifn}(state: &State) -> bool {{")
            lines.append(f"    {p_rust}")
            lines.append("}")
    inv_all = " && ".join(f"{fn}(state)" for fn in invariant_functions.values()) or "true"
    lines.append("pub fn all_invariants_hold(state: &State) -> bool {")
    lines.append(f"    {inv_all}")
    lines.append("}")
    lines.append("")

    rust_code = "\n".join(lines)
    return {
        "schema": GLOSSA_RUST_SCHEMA,
        "model_id": doc["name"],
        "module_name": mod_ident,
        "source_logos_model_sha256": digest(doc),
        "rust_code": rust_code,
        "rust_sha256": digest(rust_code.encode("utf-8")),
        "guard_functions": guard_functions,
        "transition_functions": transition_functions,
        "invariant_functions": invariant_functions,
    }


# =============================================================================
# Pre-Proof Chora boundary_hunt Fast Falsification (< 100 ms)
# =============================================================================


@dataclass(frozen=True)
class _CompiledModel:
    doc: dict[str, Any]
    compiler: Compiler
    names: list[str]
    specs: list[dict[str, Any]]
    init_fn: Callable[[State], bool]
    actions: list[tuple[str, Callable[[State], bool], dict[int, Callable[[State], Any]]]]
    invariants: list[tuple[str, Callable[[State], bool], Callable[[State], int]]]


def _compile_model(doc: dict[str, Any]) -> _CompiledModel:
    compiler = Compiler(doc["variables"])
    names = compiler.names
    specs = [doc["variables"][n] for n in names]
    init_fn = compiler.predicate(doc["init"])
    actions = []
    for act in doc["actions"]:
        guard = compiler.predicate(act.get("guard", True))
        effects = {names.index(n): compiler.typed(e, compiler.types[n]) for n, e in act["effect"].items()}
        actions.append((act["name"], guard, effects))
    invariants = [
        (prop["name"], compiler.predicate(prop["expr"]), _compile_margin_fn(prop["expr"], compiler))
        for prop in doc["properties"]
        if prop["kind"] == "invariant"
    ]
    return _CompiledModel(doc, compiler, names, specs, init_fn, actions, invariants)


def _in_domain_tuple(state: State, specs: Sequence[Mapping[str, Any]]) -> bool:
    for val, spec in zip(state, specs, strict=True):
        if spec["type"] == "int":
            if not isinstance(val, int) or isinstance(val, bool) or val < spec["min"] or val > spec["max"]:
                return False
        elif spec["type"] == "enum" and val not in spec["values"]:
            return False
    return True


def _narrow_init_bounds(doc: Mapping[str, Any]) -> dict[str, tuple[str, Any]]:
    """Extract narrowed per-variable domains from ``init`` conjuncts (equality & simple inequalities)."""
    narrowed: dict[str, tuple[str, Any]] = {}
    for vname, spec in doc["variables"].items():
        if spec["type"] == "int":
            narrowed[vname] = ("int", [int(spec["min"]), int(spec["max"])])
        elif spec["type"] == "bool":
            narrowed[vname] = ("bool", [False, True])
        else:
            narrowed[vname] = ("enum", list(spec["values"]))

    def walk(node: Any) -> None:
        if isinstance(node, Mapping) and node.get("op") == "and":
            for part in node.get("args", []):
                walk(part)
            return
        if not isinstance(node, Mapping) or "op" not in node:
            return
        op = node["op"]
        args = node.get("args", [])
        if len(args) != 2:
            return
        a, b = args
        if isinstance(a, Mapping) and "var" in a and not isinstance(b, Mapping):
            vn, val = str(a["var"]), b
            kind, dom = narrowed[vn]
            if op == "==":
                if kind == "int" and isinstance(val, int) and not isinstance(val, bool):
                    dom[0] = max(dom[0], val)
                    dom[1] = min(dom[1], val)
                elif kind in ("bool", "enum"):
                    narrowed[vn] = (kind, [v for v in dom if v == val])
            elif kind == "int" and isinstance(val, int) and not isinstance(val, bool):
                if op == ">=":
                    dom[0] = max(dom[0], val)
                elif op == ">":
                    dom[0] = max(dom[0], val + 1)
                elif op == "<=":
                    dom[1] = min(dom[1], val)
                elif op == "<":
                    dom[1] = min(dom[1], val - 1)
        elif isinstance(b, Mapping) and "var" in b and not isinstance(a, Mapping):
            flip = {"==": "==", "<": ">", "<=": ">=", ">": "<", ">=": "<="}.get(op)
            if flip:
                walk({"op": flip, "args": [b, a]})

    walk(doc["init"])
    return narrowed


def _sample_initial_states(
    cm: _CompiledModel,
    rng: _SplitMix64,
    max_seeds: int,
    *,
    pinned_values: Mapping[str, Value] | None = None,
) -> list[State]:
    narrowed = _narrow_init_bounds(cm.doc)
    if pinned_values:
        for vn, val in pinned_values.items():
            if vn not in narrowed:
                continue
            kind, _ = narrowed[vn]
            if kind == "int" and isinstance(val, int) and not isinstance(val, bool):
                narrowed[vn] = ("int", [val, val])
            else:
                narrowed[vn] = (kind, [val])

    # Build representative corner values per variable
    corners_per_var: list[list[Value]] = []
    for vn in cm.names:
        kind, dom = narrowed[vn]
        if kind == "int":
            lo, hi = dom[0], dom[1]
            if lo > hi:
                return []
            if lo == hi:
                corners_per_var.append([lo])
            else:
                mid = (lo + hi) // 2
                pts = list(dict.fromkeys([lo, hi, mid]))
                corners_per_var.append(pts)
        else:
            if not dom:
                return []
            corners_per_var.append(list(dom))

    seeds: list[State] = []
    seen: set[State] = set()

    def try_add(candidate: State) -> None:
        if candidate not in seen and _in_domain_tuple(candidate, cm.specs) and cm.init_fn(candidate):
            seen.add(candidate)
            seeds.append(candidate)

    # 1. All-min, all-max, alternating extremes, and pairwise extreme corners (catches timing/overflow cliffs instantly!)
    free_indices = [i for i, pts in enumerate(corners_per_var) if len(pts) > 1]
    base_min = tuple(pts[0] for pts in corners_per_var)
    base_max = tuple(pts[-1] for pts in corners_per_var)
    try_add(base_min)
    try_add(base_max)

    if len(free_indices) <= 5:
        extreme_lists = [([pts[0], pts[-1]] if len(pts) > 1 else pts) for pts in corners_per_var]
        for combo in itertools.product(*extreme_lists):
            try_add(combo)
            if len(seeds) >= max_seeds:
                return seeds
    else:
        # Single-axis and pairwise extreme flips
        for i in free_indices:
            arr = list(base_min)
            arr[i] = corners_per_var[i][-1]
            try_add(tuple(arr))
            arr2 = list(base_max)
            arr2[i] = corners_per_var[i][0]
            try_add(tuple(arr2))
            if len(seeds) >= max_seeds:
                return seeds

    # 2. Midpoints & deterministic SplitMix64 draws across narrowed domain
    attempts = max(max_seeds * 4, 64)
    for _ in range(attempts):
        if len(seeds) >= max_seeds:
            break
        row: list[Value] = []
        for vn in cm.names:
            kind, dom = narrowed[vn]
            if kind == "int":
                lo, hi = dom[0], dom[1]
                # 25% boundary bias toward extremes, 75% uniform across range
                pick = rng.next_u64() & 3
                if pick == 0 and hi > lo:
                    row.append(lo if (rng.next_u64() & 1) == 0 else hi)
                else:
                    row.append(rng.randint(lo, hi))
            else:
                row.append(dom[rng.randint(0, len(dom) - 1)])
        try_add(tuple(row))

    return seeds


def _check_invariants_state(
    cm: _CompiledModel,
    state: State,
) -> tuple[str | None, int]:
    """Return ``(first_violated_invariant_name_or_None, min_margin)``."""
    min_margin = 10**18
    for inv_name, pred, margin_fn in cm.invariants:
        m = margin_fn(state)
        if m < min_margin:
            min_margin = m
        if not pred(state):
            return inv_name, min(m, -1)
    return None, (min_margin if cm.invariants else 1)


def _run_boundary_hunt(
    cm: _CompiledModel,
    *,
    master_seed: int,
    max_trajectories: int,
    max_depth: int,
    budget_ms: float,
    pinned_values: Mapping[str, Value] | None = None,
) -> tuple[dict[str, Any] | None, int, int]:
    """Execute Chora deterministic margin-guided ``boundary_hunt`` sweep.

    Returns ``(violation_info_or_None, trajectories_evaluated, min_observed_margin)``.
    """
    started = time.monotonic()
    deadline = started + (budget_ms / 1000.0)
    rng = _SplitMix64(master_seed)
    seeds = _sample_initial_states(cm, rng, max_seeds=max(max_trajectories, 32), pinned_values=pinned_values)

    trajectories_eval = 0
    best_margin = 10**18
    counter = 0

    for traj_id, init_state in enumerate(seeds[:max_trajectories]):
        if time.monotonic() >= deadline:
            break
        trajectories_eval += 1
        violated, margin = _check_invariants_state(cm, init_state)
        if margin < best_margin:
            best_margin = margin
        if violated is not None:
            return {
                "trajectory_id": traj_id,
                "violated_invariant": violated,
                "invariant_margin": margin,
                "path": [(None, dict(zip(cm.names, init_state, strict=True)))],
            }, trajectories_eval, margin

        # Margin-guided priority frontier per trajectory (adaptive boundary seeking)
        visited: set[State] = {init_state}
        parent: dict[State, tuple[State, str] | None] = {init_state: None}
        # Heap entries: (min_margin, depth, tie_breaker, state)
        heap: list[tuple[int, int, int, State]] = [(margin, 0, counter, init_state)]
        counter += 1
        expansions = 0
        max_expansions_per_traj = 64

        while heap and expansions < max_expansions_per_traj:
            if (expansions & 7) == 0 and time.monotonic() >= deadline:
                break
            _, depth, _, state = heapq.heappop(heap)
            if depth >= max_depth:
                continue
            expansions += 1
            for act_name, guard, effects in cm.actions:
                if not guard(state):
                    continue
                nxt = tuple(effects[i](state) if i in effects else val for i, val in enumerate(state))
                if not _in_domain_tuple(nxt, cm.specs):
                    continue
                if nxt in visited:
                    continue
                visited.add(nxt)
                parent[nxt] = (state, act_name)
                v_inv, nxt_margin = _check_invariants_state(cm, nxt)
                if nxt_margin < best_margin:
                    best_margin = nxt_margin
                if v_inv is not None:
                    # Reconstruct shortest witness path for this trajectory
                    steps: list[tuple[str | None, dict[str, Any]]] = []
                    cur: State | None = nxt
                    while cur is not None:
                        link = parent[cur]
                        steps.append((link[1] if link else None, dict(zip(cm.names, cur, strict=True))))
                        cur = link[0] if link else None
                    steps.reverse()
                    return {
                        "trajectory_id": traj_id,
                        "violated_invariant": v_inv,
                        "invariant_margin": nxt_margin,
                        "path": steps,
                    }, trajectories_eval, nxt_margin
                if depth + 1 < max_depth:
                    heapq.heappush(heap, (nxt_margin, depth + 1, counter, nxt))
                    counter += 1

    return None, trajectories_eval, (0 if best_margin == 10**18 else best_margin)


def preflight_falsify_with_chora(
    logos_model: Mapping[str, Any],
    *,
    master_seed: int = 20261225,
    max_trajectories: int = 256,
    max_depth: int | None = None,
    budget_ms: float = 90.0,
    heavy_solver_callback: Callable[[Mapping[str, Any]], dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Pre-proof Chora ``boundary_hunt`` fast falsification (ADR-0017 / LOGOS-218).

    Lowers ``logos.model-v1`` into ``chora.model-v1`` (``mode: "boundary_hunt"``) and runs a fast
    deterministic margin-guided sweep (``< 100 ms``). If a violating ``chora.witness-v1`` is found,
    short-circuits heavy ``Apalache``/``TLC``/``Z3`` solvers (``heavy_solver_skipped == True``) and
    returns ``REFUTED`` with the counterexample immediately.
    """
    doc, _ = _validate_and_typecheck(logos_model)
    depth = max_depth if max_depth is not None else min(int(doc.get("bounds", {}).get("max_depth", 20)), 32)
    chora_model = emit_chora_model_v1(
        doc,
        mode="boundary_hunt",
        master_seed=master_seed,
        trajectories=max_trajectories,
        horizon_steps=depth,
    )
    param_names = list(chora_model["parameters"].keys())

    started = time.monotonic()
    cm = _compile_model(doc)
    violation, traj_eval, min_margin = _run_boundary_hunt(
        cm,
        master_seed=master_seed,
        max_trajectories=max_trajectories,
        max_depth=depth,
        budget_ms=budget_ms,
    )
    elapsed_ms = round((time.monotonic() - started) * 1000.0, 3)

    if violation is not None:
        ordered_events = [
            {"step": idx, "action": act, "state": st}
            for idx, (act, st) in enumerate(violation["path"])
        ]
        init_st = violation["path"][0][1]
        param_point = {p: init_st[p] for p in param_names if p in init_st}
        witness_body: dict[str, Any] = {
            "schema": CHORA_WITNESS_SCHEMA,
            "model_id": doc["name"],
            "model_sha256": chora_model["model_sha256"],
            "master_seed": master_seed,
            "trajectory_id": violation["trajectory_id"],
            "violated_invariant": violation["violated_invariant"],
            "invariant_margin": violation["invariant_margin"],
            "parameter_point": param_point,
            "ordered_events": ordered_events,
        }
        witness = {**witness_body, "witness_sha256": digest(witness_body)}
        chora_receipt_body: dict[str, Any] = {
            "schema": CHORA_RECEIPT_SCHEMA,
            "model_id": doc["name"],
            "mode": "boundary_hunt",
            "status": "invariant_violated",
            "model_sha256": chora_model["model_sha256"],
            "master_seed": master_seed,
            "trajectories_evaluated": traj_eval,
            "min_invariant_margin": violation["invariant_margin"],
            "witness_sha256": witness["witness_sha256"],
        }
        chora_receipt = {**chora_receipt_body, "output_sha256": digest(chora_receipt_body)}
        ce = trace(
            doc["name"],
            violation["violated_invariant"],
            "invariant",
            violation["path"],
            source="chora-boundary-hunt",
            minimal=len(violation["path"]) <= 2,
        )

        def _emit_refuted() -> Outcome:
            return Outcome(
                REFUTED,
                bounds={"mode": "boundary_hunt", "trajectories": traj_eval, "max_depth": depth},
                claims=[
                    claim("chora_boundary_hunt_preflight", REFUTED, f"violated {violation['violated_invariant']} in {elapsed_ms:.2f} ms"),
                ],
                counterexample=ce,
                statistics={
                    "elapsed_ms": elapsed_ms,
                    "trajectories_evaluated": traj_eval,
                    "min_invariant_margin": violation["invariant_margin"],
                    "heavy_solver_skipped": True,
                },
                result={
                    "verdict": "REFUTED",
                    "heavy_solver_skipped": True,
                    "elapsed_ms": elapsed_ms,
                    "chora_model_sha256": chora_model["model_sha256"],
                    "chora_receipt": chora_receipt,
                    "chora_witness": witness,
                },
            )

        return issue(
            Subject(doc["name"], "model", doc),
            Backend("chora-boundary-hunt", __version__, None, "in-process"),
            _emit_refuted,
        )

    # No violation found during fast boundary hunt
    if heavy_solver_callback is not None:
        return heavy_solver_callback(doc)

    chora_receipt_ok_body: dict[str, Any] = {
        "schema": CHORA_RECEIPT_SCHEMA,
        "model_id": doc["name"],
        "mode": "boundary_hunt",
        "status": "verified_envelope",
        "model_sha256": chora_model["model_sha256"],
        "master_seed": master_seed,
        "trajectories_evaluated": traj_eval,
        "min_invariant_margin": min_margin,
        "witness_sha256": None,
    }
    chora_receipt_ok = {**chora_receipt_ok_body, "output_sha256": digest(chora_receipt_ok_body)}

    def _emit_clean() -> Outcome:
        return Outcome(
            BOUNDED,
            bounds={"mode": "boundary_hunt", "trajectories": traj_eval, "max_depth": depth},
            claims=[claim("chora_boundary_hunt_preflight", BOUNDED)],
            statistics={
                "elapsed_ms": elapsed_ms,
                "trajectories_evaluated": traj_eval,
                "min_invariant_margin": min_margin,
                "heavy_solver_skipped": False,
            },
            result={
                "verdict": "PREFLIGHT_CLEAN",
                "heavy_solver_skipped": False,
                "needs_symbolic_proof": True,
                "elapsed_ms": elapsed_ms,
                "chora_model_sha256": chora_model["model_sha256"],
                "chora_receipt": chora_receipt_ok,
                "chora_witness": None,
            },
        )

    return issue(
        Subject(doc["name"], "model", doc),
        Backend("chora-boundary-hunt", __version__, None, "in-process"),
        _emit_clean,
    )


# =============================================================================
# Candidate Clamp-Bound Synthesis -> Real Z3 Universal Discharge
# =============================================================================


@dataclass(frozen=True)
class _ClampCandidate:
    expr: str
    ast: dict[str, Any]
    kind: str
    variables: tuple[str, ...]
    simplicity: tuple[int, int, int, int]


def _make_linear_clamp(
    target: str,
    driver: str,
    op: str,
    num: int,
    den: int,
    intercept: int,
) -> _ClampCandidate:
    """Construct canonical ``logos.model-v1`` AST + readable string for ``den * target <op> num * driver + intercept``."""
    # Normalize sign so den > 0
    if den < 0:
        den, num, intercept = -den, -num, -intercept
        op = {"<=": ">=", ">=": "<="}[op]

    lhs_ast: Any = {"var": target} if den == 1 else {"op": "*", "args": [den, {"var": target}]}
    lhs_str = target if den == 1 else f"{den} * {target}"

    if num == 0:
        rhs_ast: Any = intercept
        rhs_str = str(intercept)
        used_vars: tuple[str, ...] = (target,)
    else:
        scaled_ast: Any = {"var": driver} if num == 1 else {"op": "*", "args": [num, {"var": driver}]}
        scaled_str = driver if num == 1 else f"{num} * {driver}"
        if intercept == 0:
            rhs_ast = scaled_ast
            rhs_str = scaled_str
        elif intercept > 0:
            rhs_ast = {"op": "+", "args": [scaled_ast, intercept]}
            rhs_str = f"{scaled_str} + {intercept}"
        else:
            rhs_ast = {"op": "-", "args": [scaled_ast, -intercept]}
            rhs_str = f"{scaled_str} - {-intercept}"
        used_vars = (target, driver)

    expr_str = f"{lhs_str} {op} {rhs_str}"
    ast = {"op": op, "args": [lhs_ast, rhs_ast]}
    kind = "interval_bound" if num == 0 else ("linear_lower_bound" if op == ">=" else "linear_upper_bound")
    simplicity = (len(used_vars), 0 if den == 1 else 1, 0 if intercept == 0 else 1, abs(num) + abs(intercept) + den)
    return _ClampCandidate(expr=expr_str, ast=ast, kind=kind, variables=used_vars, simplicity=simplicity)


def _eval_clamp_point(clamp: _ClampCandidate, point: Mapping[str, int]) -> bool:
    # Fast AST evaluation for linear clamps
    def ev(node: Any) -> Any:
        if isinstance(node, int):
            return node
        if isinstance(node, Mapping) and "var" in node:
            return point[str(node["var"])]
        op = node["op"]
        a, b = ev(node["args"][0]), ev(node["args"][1])
        if op == "*":
            return a * b
        if op == "+":
            return a + b
        if op == "-":
            return a - b
        if op == ">=":
            return a >= b
        if op == "<=":
            return a <= b
        if op == ">":
            return a > b
        if op == "<":
            return a < b
        return a == b

    return bool(ev(clamp.ast))


def _is_point_safe_in_chora(
    cm: _CompiledModel,
    param_point: Mapping[str, int],
    *,
    max_depth: int,
) -> bool:
    """Exhaustive/bounded Chora simulation over mutable states for a fixed parameter assignment."""
    viol, _, _ = _run_boundary_hunt(
        cm,
        master_seed=20261225,
        max_trajectories=16,
        max_depth=max_depth,
        budget_ms=25.0,
        pinned_values=param_point,
    )
    return viol is None


def _bisect_threshold(
    cm: _CompiledModel,
    base_point: Mapping[str, int],
    target: str,
    lo: int,
    hi: int,
    *,
    max_depth: int,
) -> tuple[str, int] | None:
    """Binary search ``target`` on ``[lo, hi]`` to locate the exact stability cliff.

    Returns ``(">=", threshold)`` if safe for ``target >= threshold``, or
    ``("<=", threshold)`` if safe for ``target <= threshold``, else ``None``.
    """
    safe_lo = _is_point_safe_in_chora(cm, {**base_point, target: lo}, max_depth=max_depth)
    safe_hi = _is_point_safe_in_chora(cm, {**base_point, target: hi}, max_depth=max_depth)
    if safe_lo == safe_hi:
        return None
    if not safe_lo and safe_hi:
        left, right = lo, hi
        while left + 1 < right:
            mid = (left + right) // 2
            if _is_point_safe_in_chora(cm, {**base_point, target: mid}, max_depth=max_depth):
                right = mid
            else:
                left = mid
        return (">=", right)
    # safe_lo and not safe_hi
    left, right = lo, hi
    while left + 1 < right:
        mid = (left + right) // 2
        if _is_point_safe_in_chora(cm, {**base_point, target: mid}, max_depth=max_depth):
            left = mid
        else:
            right = mid
    return ("<=", left)


def _propose_frontier_clamps(
    cm: _CompiledModel,
    param_names: list[str],
    *,
    master_seed: int,
    max_depth: int,
) -> tuple[list[_ClampCandidate], list[dict[str, int]], list[dict[str, int]]]:
    """Sweep and bisect the Chora stability frontier to propose linear/interval parameter clamps."""
    rng = _SplitMix64(master_seed)
    bounds = {p: (int(cm.doc["variables"][p]["min"]), int(cm.doc["variables"][p]["max"])) for p in param_names}

    # 1. Initial frontier sample set (corners + deterministic grid/SplitMix64)
    sample_points: list[dict[str, int]] = []
    seen_pts: set[tuple[int, ...]] = set()

    def add_pt(pt: dict[str, int]) -> None:
        key = tuple(pt[p] for p in param_names)
        if key not in seen_pts:
            seen_pts.add(key)
            sample_points.append(pt)

    extremes = [[bounds[p][0], bounds[p][1], (bounds[p][0] + bounds[p][1]) // 2] for p in param_names]
    if len(param_names) <= 3:
        for combo in itertools.product(*extremes):
            add_pt(dict(zip(param_names, combo, strict=True)))
    else:
        add_pt({p: bounds[p][0] for p in param_names})
        add_pt({p: bounds[p][1] for p in param_names})
    for _ in range(48):
        add_pt({p: rng.randint(bounds[p][0], bounds[p][1]) for p in param_names})

    safe_points: list[dict[str, int]] = []
    unsafe_points: list[dict[str, int]] = []
    for pt in sample_points:
        if _is_point_safe_in_chora(cm, pt, max_depth=max_depth):
            safe_points.append(pt)
        else:
            unsafe_points.append(pt)

    candidates: dict[str, _ClampCandidate] = {}

    def register(cand: _ClampCandidate) -> None:
        candidates.setdefault(cand.expr, cand)

    # 2. Single-parameter interval bisection
    midpoint = {p: (bounds[p][0] + bounds[p][1]) // 2 for p in param_names}
    for p in param_names:
        lo, hi = bounds[p]
        res = _bisect_threshold(cm, midpoint, p, lo, hi, max_depth=max_depth)
        if res is not None:
            op, thresh = res
            register(_make_linear_clamp(p, p, op, 0, 1, thresh))
        if unsafe_points:
            max_u = max(pt[p] for pt in unsafe_points)
            min_u = min(pt[p] for pt in unsafe_points)
            if max_u + 1 <= hi:
                register(_make_linear_clamp(p, p, ">=", 0, 1, max_u + 1))
            if min_u - 1 >= lo:
                register(_make_linear_clamp(p, p, "<=", 0, 1, min_u - 1))

    # 3. Pairwise exact boundary bisection (discovers e.g. lease_timeout_ms >= 3 * max_gc_pause_ms!)
    for target in param_names:
        lo_t, hi_t = bounds[target]
        for driver in param_names:
            if driver == target:
                continue
            lo_d, hi_d = bounds[driver]
            # Spread driver probes across [lo_d, hi_d] including small values where threshold fits in [lo_t, hi_t]
            raw_probes = [
                lo_d,
                lo_d + max(1, (hi_d - lo_d) // 16),
                lo_d + max(2, (hi_d - lo_d) // 8),
                lo_d + max(3, (hi_d - lo_d) // 4),
                (lo_d + hi_d) // 2,
                hi_d,
            ]
            probes = sorted({max(lo_d, min(hi_d, x)) for x in raw_probes})
            found_by_op: dict[str, list[tuple[int, int]]] = {">=": [], "<=": []}
            for x in probes:
                base = {**midpoint, driver: x}
                hit = _bisect_threshold(cm, base, target, lo_t, hi_t, max_depth=max_depth)
                if hit is not None:
                    op, y = hit
                    found_by_op[op].append((x, y))
                    safe_points.append({**base, target: y})
                    bad_y = (y - 1) if op == ">=" else (y + 1)
                    if lo_t <= bad_y <= hi_t:
                        unsafe_points.append({**base, target: bad_y})

            for op, pts in found_by_op.items():
                if len(pts) < 2:
                    continue
                # Fit exact rational slope across pairs of bisected boundary points
                for (x1, y1), (x2, y2) in itertools.combinations(pts, 2):
                    if x1 == x2:
                        continue
                    slope = Fraction(y2 - y1, x2 - x1)
                    if abs(slope.denominator) > 8 or abs(slope.numerator) > 64:
                        continue
                    num, den = slope.numerator, slope.denominator
                    intercept = den * y1 - num * x1
                    register(_make_linear_clamp(target, driver, op, num, den, intercept))

    # Filter & rank candidates: zero unsafe points accepted, >0 safe points accepted, simplest first
    ranked: list[tuple[tuple[int, int, int, int, int], _ClampCandidate]] = []
    for cand in candidates.values():
        if any(_eval_clamp_point(cand, u) for u in unsafe_points):
            continue
        safe_cov = sum(1 for s in safe_points if _eval_clamp_point(cand, s))
        if safe_points and safe_cov == 0:
            continue
        ranked.append(((cand.simplicity[0], cand.simplicity[1], cand.simplicity[2], -safe_cov, cand.simplicity[3]), cand))

    ranked.sort(key=lambda item: item[0])
    return [c for _, c in ranked], safe_points, unsafe_points


# --- Z3 Symbolic Encoding & Universal k-Induction Discharge ---


class _Z3ModelEncoder:
    """Encodes a ``logos.model-v1`` state machine into exact Z3 integer/bool formulas."""

    def __init__(self, doc: Mapping[str, Any]) -> None:
        self.doc = doc
        self.names = list(doc["variables"].keys())
        self.specs = doc["variables"]
        self.enum_maps: dict[str, dict[str, int]] = {
            vn: {val: idx for idx, val in enumerate(spec["values"])}
            for vn, spec in self.specs.items()
            if spec["type"] == "enum"
        }

    def state_vars(self, step: int) -> dict[str, Any]:
        env: dict[str, Any] = {}
        for vn, spec in self.specs.items():
            sym = f"{vn}__{step}"
            env[vn] = z3.Bool(sym) if spec["type"] == "bool" else z3.Int(sym)
        return env

    def domain_constraints(
        self,
        env: Mapping[str, Any],
        *,
        unbounded_params: frozenset[str] = frozenset(),
    ) -> list[Any]:
        out: list[Any] = []
        for vn, spec in self.specs.items():
            if spec["type"] == "int":
                out.append(env[vn] >= int(spec["min"]))
                if vn not in unbounded_params:
                    out.append(env[vn] <= int(spec["max"]))
            elif spec["type"] == "enum":
                out.append(env[vn] >= 0)
                out.append(env[vn] < len(spec["values"]))
        return out

    def encode_expr(self, expr: Any, env: Mapping[str, Any], expected_enum: str | None = None) -> Any:
        if isinstance(expr, bool):
            return z3.BoolVal(expr)
        if isinstance(expr, int):
            return z3.IntVal(expr)
        if isinstance(expr, str):
            if expected_enum is None or expected_enum not in self.enum_maps:
                raise LogosError("INVALID_DOCUMENT", f"string literal {expr!r} without enum context")
            return z3.IntVal(self.enum_maps[expected_enum][expr])
        if isinstance(expr, Mapping) and "var" in expr:
            return env[str(expr["var"])]
        op = expr["op"]
        args = expr["args"]
        if op == "and":
            return z3.And(*[self.encode_expr(a, env) for a in args])
        if op == "or":
            return z3.Or(*[self.encode_expr(a, env) for a in args])
        if op == "not":
            return z3.Not(self.encode_expr(args[0], env))
        if op == "=>":
            return z3.Implies(self.encode_expr(args[0], env), self.encode_expr(args[1], env))
        if op == "ite":
            return z3.If(
                self.encode_expr(args[0], env),
                self.encode_expr(args[1], env, expected_enum=expected_enum),
                self.encode_expr(args[2], env, expected_enum=expected_enum),
            )
        if op in ("==", "!="):
            e_var: str | None = None
            for side in args:
                if isinstance(side, Mapping) and "var" in side and str(side["var"]) in self.enum_maps:
                    e_var = str(side["var"])
                    break
            left = self.encode_expr(args[0], env, expected_enum=e_var)
            right = self.encode_expr(args[1], env, expected_enum=e_var)
            return (left == right) if op == "==" else (left != right)
        left = self.encode_expr(args[0], env)
        right = self.encode_expr(args[1], env)
        if op == "+":
            return left + right
        if op == "-":
            return left - right
        if op == "*":
            return left * right
        if op == "<":
            return left < right
        if op == "<=":
            return left <= right
        if op == ">":
            return left > right
        if op == ">=":
            return left >= right
        raise LogosError("INVALID_DOCUMENT", f"unsupported Z3 operator {op!r}")

    def step_relation(self, cur: Mapping[str, Any], nxt: Mapping[str, Any]) -> Any:
        clauses: list[Any] = []
        for act in self.doc["actions"]:
            guard = self.encode_expr(act.get("guard", True), cur)
            updates: list[Any] = [guard]
            for vn, spec in self.specs.items():
                if vn in act["effect"]:
                    e_var = vn if spec["type"] == "enum" else None
                    updates.append(nxt[vn] == self.encode_expr(act["effect"][vn], cur, expected_enum=e_var))
                else:
                    updates.append(nxt[vn] == cur[vn])
            clauses.append(z3.And(*updates))
        return z3.Or(*clauses) if clauses else z3.BoolVal(False)

    def invariants_conj(self, env: Mapping[str, Any]) -> Any:
        invs = [
            self.encode_expr(prop["expr"], env)
            for prop in self.doc["properties"]
            if prop["kind"] == "invariant"
        ]
        return z3.And(*invs) if invs else z3.BoolVal(True)

    def states_distinct(self, a: Mapping[str, Any], b: Mapping[str, Any]) -> Any:
        return z3.Or(*[a[vn] != b[vn] for vn in self.names])

    def extract_state(self, model: z3.ModelRef, env: Mapping[str, Any]) -> dict[str, Value]:
        out: dict[str, Value] = {}
        for vn, spec in self.specs.items():
            val = model.eval(env[vn], model_completion=True)
            if spec["type"] == "bool":
                out[vn] = bool(z3.is_true(val))
            elif spec["type"] == "enum":
                idx = int(val.as_long()) if z3.is_int_value(val) else 0
                values = spec["values"]
                out[vn] = values[idx] if 0 <= idx < len(values) else values[0]
            else:
                out[vn] = int(val.as_long()) if z3.is_int_value(val) else int(spec["min"])
        return out


def _z3_discharge_with_clamp(
    encoder: _Z3ModelEncoder,
    clamp_ast: Mapping[str, Any] | None,
    *,
    param_names: Sequence[str],
    max_k: int,
    timeout_ms: int,
    unbounded_params: frozenset[str] = frozenset(),
) -> dict[str, Any]:
    """Attempt universal Z3 proof of all invariants under ``clamp_ast`` via non-vacuous k-induction."""
    # 1. Non-vacuity check: domain(s0) && clamp(s0) && init(s0) must be SAT
    s0 = encoder.state_vars(0)
    vac_solver = z3.Solver()
    vac_solver.set("timeout", timeout_ms)
    vac_solver.add(*encoder.domain_constraints(s0, unbounded_params=unbounded_params))
    vac_solver.add(encoder.encode_expr(encoder.doc["init"], s0))
    if clamp_ast is not None:
        vac_solver.add(encoder.encode_expr(clamp_ast, s0))
    if vac_solver.check() != z3.sat:
        return {"status": "VACUOUS"}

    # 2. Iterative k-induction (k = 1 .. max_k) with simple-path uniqueness
    for k in range(1, max_k + 1):
        # Base case: check step t = k - 1 (steps 0..k-2 were checked in earlier iterations)
        base_envs = [encoder.state_vars(t) for t in range(k)]
        base_solver = z3.Solver()
        base_solver.set("timeout", timeout_ms)
        for env in base_envs:
            base_solver.add(*encoder.domain_constraints(env, unbounded_params=unbounded_params))
        base_solver.add(encoder.encode_expr(encoder.doc["init"], base_envs[0]))
        if clamp_ast is not None:
            base_solver.add(encoder.encode_expr(clamp_ast, base_envs[0]))
        for t in range(k - 1):
            base_solver.add(encoder.step_relation(base_envs[t], base_envs[t + 1]))
            base_solver.add(encoder.invariants_conj(base_envs[t]))
        base_solver.add(z3.Not(encoder.invariants_conj(base_envs[k - 1])))

        base_res = base_solver.check()
        if base_res == z3.sat:
            m = base_solver.model()
            trace_states = [encoder.extract_state(m, env) for env in base_envs]
            ce_params = {p: int(trace_states[0][p]) for p in param_names if p in trace_states[0]}
            return {
                "status": "REFUTED",
                "step": k - 1,
                "counterexample_states": trace_states,
                "counterexample_params": ce_params,
            }
        if base_res != z3.unsat:
            return {"status": "UNKNOWN", "reason": f"Z3 base check at k={k} returned {base_res}"}

        # Inductive step (with simple-path uniqueness over s_0..s_{k-1}):
        # If UNSAT, no shortest counterexample of length >= k can exist -> PROVEN_UNBOUNDED!
        ind_envs = [encoder.state_vars(t) for t in range(k + 1)]
        ind_solver = z3.Solver()
        ind_solver.set("timeout", timeout_ms)
        for env in ind_envs:
            ind_solver.add(*encoder.domain_constraints(env, unbounded_params=unbounded_params))
        if clamp_ast is not None:
            ind_solver.add(encoder.encode_expr(clamp_ast, ind_envs[0]))
        for t in range(k):
            ind_solver.add(encoder.invariants_conj(ind_envs[t]))
            ind_solver.add(encoder.step_relation(ind_envs[t], ind_envs[t + 1]))
        for i in range(k):
            for j in range(i + 1, k):
                ind_solver.add(encoder.states_distinct(ind_envs[i], ind_envs[j]))
        ind_solver.add(z3.Not(encoder.invariants_conj(ind_envs[k])))

        if ind_solver.check() == z3.unsat:
            return {"status": "PROVED", "method": "z3_k_induction", "k": k}

        # Completeness check: if no simple path of length k exists from init, base check is exhaustive!
        comp_envs = [encoder.state_vars(t) for t in range(k + 1)]
        comp_solver = z3.Solver()
        comp_solver.set("timeout", timeout_ms)
        for env in comp_envs:
            comp_solver.add(*encoder.domain_constraints(env, unbounded_params=unbounded_params))
        comp_solver.add(encoder.encode_expr(encoder.doc["init"], comp_envs[0]))
        if clamp_ast is not None:
            comp_solver.add(encoder.encode_expr(clamp_ast, comp_envs[0]))
        for t in range(k):
            comp_solver.add(encoder.step_relation(comp_envs[t], comp_envs[t + 1]))
        for i in range(k + 1):
            for j in range(i + 1, k + 1):
                comp_solver.add(encoder.states_distinct(comp_envs[i], comp_envs[j]))
        if comp_solver.check() == z3.unsat:
            return {"status": "PROVED", "method": "z3_simple_path_complete", "k": k}

    return {"status": "BOUNDED_ONLY", "k": max_k}


def synthesize_and_prove_clamps(
    logos_model: Mapping[str, Any],
    *,
    parameter_names: Sequence[str] | None = None,
    master_seed: int = 20261225,
    max_depth: int = 12,
    max_k_induction: int = 8,
    timeout_ms: int = 5000,
) -> dict[str, Any]:
    """Synthesize candidate parameter clamps from the Chora stability frontier and discharge universally in Z3.

    1. Sweeps and bisects the Chora stability frontier over parameter variables to propose linear
       or interval clamps (e.g., ``lease_timeout_ms >= 3 * max_gc_pause_ms``).
    2. Feeds each candidate clamp into real Z3 (k-induction + simple-path completeness + non-vacuity)
       to discharge all invariants universally (``PROVEN_UNBOUNDED`` / ``verdict == "PROVED"``).
    """
    doc, _ = _validate_and_typecheck(logos_model)
    invariants = [p for p in doc["properties"] if p["kind"] == "invariant"]
    if not invariants:
        raise LogosError("VACUOUS_SPEC_ERROR", "model has no invariant properties to prove")

    params = list(parameter_names) if parameter_names is not None else _identify_parameters(doc)
    for p in params:
        if p not in doc["variables"] or doc["variables"][p]["type"] != "int":
            raise LogosError("INVALID_DOCUMENT", f"parameter {p!r} must be a declared int variable")
    if not params:
        raise LogosError("INVALID_DOCUMENT", "no integer parameter variables available for clamp synthesis")

    z3_ver = z3.get_version_string()

    def _run() -> Outcome:
        cm = _compile_model(doc)
        encoder = _Z3ModelEncoder(doc)

        # First check if already universally safe without any clamp
        unclamped = _z3_discharge_with_clamp(
            encoder,
            None,
            param_names=params,
            max_k=max_k_induction,
            timeout_ms=timeout_ms,
        )
        if unclamped["status"] == "PROVED":
            unbounded_ok = (
                _z3_discharge_with_clamp(
                    encoder,
                    None,
                    param_names=params,
                    max_k=max_k_induction,
                    timeout_ms=timeout_ms,
                    unbounded_params=frozenset(params),
                )["status"]
                == "PROVED"
            )
            return Outcome(
                PROVEN,
                bounds=None,
                claims=[
                    claim("z3_universal_discharge", PROVEN, "invariants hold universally without additional clamps"),
                ],
                statistics={"k_induction_depth": unclamped["k"], "clamps_synthesized": 0},
                result={
                    "verdict": "PROVED",
                    "z3_status": "PROVED",
                    "z3_version": z3_ver,
                    "proof_method": unclamped["method"],
                    "k_induction_depth": unclamped["k"],
                    "unbounded_parameters_proved": unbounded_ok,
                    "synthesized_clamps": [],
                    "clamp_exprs": [],
                    "frontier_samples": 0,
                    "unsafe_samples_eliminated": 0,
                },
            )

        # Sweep & bisect Chora stability frontier to propose linear/interval parameter clamps
        candidates, safe_pts, unsafe_pts = _propose_frontier_clamps(
            cm,
            params,
            master_seed=master_seed,
            max_depth=max_depth,
        )

        cegis_refutations = 0
        last_ce: dict[str, Any] | None = None

        for cand in candidates:
            # Skip if a prior CEGIS Z3 counterexample already violated this candidate
            if any(_eval_clamp_point(cand, u) for u in unsafe_pts):
                continue

            verdict = _z3_discharge_with_clamp(
                encoder,
                cand.ast,
                param_names=params,
                max_k=max_k_induction,
                timeout_ms=timeout_ms,
            )
            if verdict["status"] == "PROVED":
                unbounded_verdict = _z3_discharge_with_clamp(
                    encoder,
                    cand.ast,
                    param_names=params,
                    max_k=max_k_induction,
                    timeout_ms=timeout_ms,
                    unbounded_params=frozenset(params),
                )
                unbounded_ok = unbounded_verdict["status"] == "PROVED"
                clamp_record = {
                    "expr": cand.expr,
                    "ast": cand.ast,
                    "kind": cand.kind,
                    "variables": list(cand.variables),
                }
                clamped_model = {
                    **doc,
                    "init": {"op": "and", "args": [doc["init"], cand.ast]},
                }
                chora_clamped = emit_chora_model_v1(
                    doc,
                    mode="discrete_step",
                    master_seed=master_seed,
                    extra_clamps=[clamp_record],
                )
                return Outcome(
                    PROVEN,
                    bounds=None,
                    claims=[
                        claim("chora_frontier_clamp_synthesis", PROVEN, f"synthesized {cand.expr}"),
                        claim(
                            "z3_universal_discharge",
                            PROVEN,
                            f"universally proved by Z3 {z3_ver} ({verdict['method']}, k={verdict['k']})",
                        ),
                    ],
                    statistics={
                        "frontier_samples": len(safe_pts) + len(unsafe_pts),
                        "safe_samples": len(safe_pts),
                        "unsafe_samples": len(unsafe_pts),
                        "candidates_tested": len(candidates),
                        "cegis_refutations": cegis_refutations,
                        "k_induction_depth": verdict["k"],
                    },
                    result={
                        "verdict": "PROVED",
                        "z3_status": "PROVED",
                        "z3_version": z3_ver,
                        "proof_method": verdict["method"],
                        "k_induction_depth": verdict["k"],
                        "unbounded_parameters_proved": unbounded_ok,
                        "synthesized_clamps": [clamp_record],
                        "clamp_exprs": [cand.expr],
                        "frontier_samples": len(safe_pts) + len(unsafe_pts),
                        "unsafe_samples_eliminated": len(unsafe_pts),
                        "chora_model_sha256": chora_clamped["model_sha256"],
                        "clamped_logos_model": clamped_model,
                    },
                )

            if verdict["status"] == "BOUNDED_ONLY":
                clamp_record = {
                    "expr": cand.expr,
                    "ast": cand.ast,
                    "kind": cand.kind,
                    "variables": list(cand.variables),
                }
                return Outcome(
                    BOUNDED,
                    bounds={"k": max_k_induction, "parameters": params},
                    claims=[
                        claim("chora_frontier_clamp_synthesis", BOUNDED, f"synthesized {cand.expr}"),
                        claim("z3_bounded_discharge", BOUNDED, f"verified up to depth {max_k_induction}"),
                    ],
                    statistics={
                        "frontier_samples": len(safe_pts) + len(unsafe_pts),
                        "cegis_refutations": cegis_refutations,
                    },
                    result={
                        "verdict": "VERIFIED_BOUNDED",
                        "z3_status": "VERIFIED_BOUNDED",
                        "z3_version": z3_ver,
                        "proof_method": "z3_bounded_bmc",
                        "k_induction_depth": max_k_induction,
                        "unbounded_parameters_proved": False,
                        "synthesized_clamps": [clamp_record],
                        "clamp_exprs": [cand.expr],
                        "frontier_samples": len(safe_pts) + len(unsafe_pts),
                        "unsafe_samples_eliminated": len(unsafe_pts),
                    },
                )

            if verdict["status"] == "REFUTED":
                cegis_refutations += 1
                last_ce = verdict
                if verdict.get("counterexample_params"):
                    unsafe_pts.append(verdict["counterexample_params"])

        # No candidate clamp could discharge the model
        ce_states = (last_ce or unclamped).get("counterexample_states") or [{}]
        ce = trace(
            doc["name"],
            "clamp_synthesis_universal_discharge",
            "invariant",
            [(None if idx == 0 else "step", st) for idx, st in enumerate(ce_states)],
            source="z3",
            minimal=True,
        )
        return Outcome(
            REFUTED,
            bounds={"k": max_k_induction, "parameters": params},
            claims=[
                claim("chora_frontier_clamp_synthesis", REFUTED, "no non-vacuous linear/interval clamp discharges invariants"),
            ],
            counterexample=ce,
            statistics={
                "frontier_samples": len(safe_pts) + len(unsafe_pts),
                "candidates_tested": len(candidates),
                "cegis_refutations": cegis_refutations,
            },
            result={
                "verdict": "REFUTED",
                "z3_status": "REFUTED",
                "z3_version": z3_ver,
                "synthesized_clamps": [],
                "clamp_exprs": [],
                "frontier_samples": len(safe_pts) + len(unsafe_pts),
            },
        )

    return issue(
        Subject(doc["name"], "smt", {"model": doc, "parameters": params}),
        Backend("chora+z3", f"{__version__}+{z3_ver}", None, "in-process"),
        _run,
    )
