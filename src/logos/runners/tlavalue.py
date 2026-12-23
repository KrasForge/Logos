"""Reads the values TLC prints, and writes a ``logos.model-v1`` as a TLA+ module."""

from __future__ import annotations

import re
from typing import Any

from ..contracts import LogosError

_TOKEN = re.compile(r'\s*(<<|>>|\|->|:>|@@|\.\.|[{}\[\](),]|"(?:\\.|[^"\\])*"|-?\d+|\w+)')


def parse(text: str) -> Any:
    """Sets become {"set": [...]}, sequences lists, records and functions objects."""
    tokens, at = [], 0
    text = text.strip()
    while at < len(text):
        match = _TOKEN.match(text, at)
        if not match:
            raise LogosError("UNREADABLE_OUTPUT", f"cannot read the TLA+ value {text[:200]!r}")
        tokens.append(match[1])
        at = match.end()
    value, rest = _value(tokens, 0)
    if rest != len(tokens):
        raise LogosError("UNREADABLE_OUTPUT", f"cannot read the TLA+ value {text[:200]!r}")
    return value


def _value(tokens: list[str], i: int) -> tuple[Any, int]:
    try:
        token = tokens[i]
        if token == "<<":
            return _list(tokens, i + 1, ">>")
        if token == "{":
            items, i = _list(tokens, i + 1, "}")
            return {"set": items}, i
        if token == "[":
            record: dict[str, Any] = {}
            i += 1
            while tokens[i] != "]":
                key = tokens[i]
                if tokens[i + 1] != "|->":
                    raise IndexError
                record[key], i = _value(tokens, i + 2)
                i += tokens[i] == ","
            return record, i + 1
        if token == "(":
            function: dict[str, Any] = {}
            i += 1
            while tokens[i] != ")":
                key, i = _value(tokens, i)
                if tokens[i] != ":>":
                    raise IndexError
                function[str(key)], i = _value(tokens, i + 1)
                i += tokens[i] == "@@"
            return function, i + 1
        if token.startswith('"'):
            return re.sub(r"\\(.)", r"\1", token[1:-1]), i + 1
        if re.fullmatch(r"-?\d+", token):
            if i + 1 < len(tokens) and tokens[i + 1] == "..":
                return {"set": list(range(int(token), int(tokens[i + 2]) + 1))}, i + 3
            return int(token), i + 1
        if re.fullmatch(r"\w+", token):
            return {"TRUE": True, "FALSE": False}.get(token, token), i + 1
    except IndexError:
        pass
    raise LogosError("UNREADABLE_OUTPUT", f"cannot read the TLA+ value {' '.join(tokens)[:200]!r}")


def _list(tokens: list[str], i: int, end: str) -> tuple[list[Any], int]:
    items = []
    while tokens[i] != end:
        item, i = _value(tokens, i)
        items.append(item)
        i += tokens[i] == ","
    return items, i + 1


_OPERATORS = {"and": "/\\", "or": "\\/", "=>": "=>", "==": "=", "!=": "#", "<": "<", "<=": "<=", ">": ">", ">=": ">=",
              "+": "+", "-": "-", "*": "*"}
_TYPES = {"bool": "Bool", "int": "Int", "enum": "Str"}


def expression(expr: Any) -> str:
    if isinstance(expr, bool):
        return str(expr).upper()
    if isinstance(expr, int):
        return f"({expr})"
    if isinstance(expr, str):
        return '"' + expr.replace("\\", "\\\\").replace('"', '\\"') + '"'
    if "var" in expr:
        return f"v_{expr['var']}"
    op, args = expr["op"], [expression(a) for a in expr["args"]]
    if op == "not":
        return f"~({args[0]})"
    if op == "ite":
        return f"(IF {args[0]} THEN {args[1]} ELSE {args[2]})"
    return "(" + f" {_OPERATORS[op]} ".join(args) + ")"


def module(model: dict[str, Any], name: str = "Lowered") -> tuple[str, str, dict[str, str]]:
    """(module, configuration, invariant -> property). ``can_reach`` has no equivalent in TLA+ and is refused."""
    variables = {n: f"v_{n}" for n in model["variables"]}
    everything = f"<<{', '.join(variables.values())}>>"
    domains = [f"{v} \\in " + ("BOOLEAN" if s["type"] == "bool" else f"({s['min']})..({s['max']})" if s["type"] == "int"
                               else "{" + ", ".join(map(expression, s["values"])) + "}")
               for v, s in zip(variables.values(), model["variables"].values(), strict=True)]
    lines = [f"---- MODULE {name} ----", "EXTENDS Integers", "VARIABLES"]
    lines.append(",\n".join(f"  \\* @type: {_TYPES[s['type']]};\n  {v}" for v, s in zip(variables.values(), model["variables"].values(), strict=True)))
    lines += ["TypeOK == " + " /\\ ".join(domains), f"Init == TypeOK /\\ {expression(model['init'])}"]
    steps = []
    for n, action in enumerate(model["actions"]):
        parts = [expression(action.get("guard", True))]
        parts += [f"{variables[k]}' = {expression(e)}" for k, e in action["effect"].items()]
        if kept := [v for k, v in variables.items() if k not in action["effect"]]:
            parts.append(f"UNCHANGED <<{', '.join(kept)}>>")
        steps.append(f"A{n}")
        lines.append(f"A{n} == " + " /\\ ".join(parts))
    if "terminal" in model:
        steps.append("Terminated")
        lines.append(f"Terminated == {expression(model['terminal'])} /\\ UNCHANGED {everything}")
    lines += ["Next == " + " \\/ ".join(steps or ["FALSE"])]
    invariants = {"TypeOK": "type_ok"}
    for n, prop in enumerate(model["properties"]):
        if prop["kind"] != "invariant":
            raise LogosError("UNSUPPORTED", f"{prop['name']}: only invariants can be lowered to TLA+")
        invariants[f"P{n}"] = prop["name"]
        lines.append(f"P{n} == {expression(prop['expr'])}")
    lines.append("====")
    return "\n".join(lines) + "\n", "INIT Init\nNEXT Next\n" + "".join(f"INVARIANT {i}\n" for i in invariants), invariants
