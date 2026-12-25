"""The neutral state-machine checker: explores a ``logos.model-v1`` breadth-first, so counterexamples are shortest.

It answers what TLA+ cannot say: ``can_reach`` is AG(from implies EF expr), "from here it stays possible", which needs
no fairness assumption.
"""

from __future__ import annotations

import itertools
import json
import sys
from collections import deque
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .. import __version__
from ..contracts import MODEL, LogosError, validate
from ..counterexample import trace
from ..receipt import BOUNDED, REFUTED, UNKNOWN, Backend, Outcome, Subject, claim, issue, worst
from . import process
from .process import Limits

MAX_STATES = 1_000_000
VACUOUS = "VACUOUS_SPEC_ERROR"
Value = str | int | bool
State = tuple[Value, ...]
Evaluate = Callable[[State], Any]

_NUMBERS: dict[str, Callable[[Any, Any], Any]] = {
    "+": lambda a, b: a + b, "-": lambda a, b: a - b, "*": lambda a, b: a * b,
    "<": lambda a, b: a < b, "<=": lambda a, b: a <= b, ">": lambda a, b: a > b, ">=": lambda a, b: a >= b,
}


class Compiler:
    """Turns expressions into functions of a state, and refuses those that mix types."""

    def __init__(self, variables: dict[str, dict[str, Any]]) -> None:
        self.names = list(variables)
        self.types = {name: {"enum": "str"}.get(spec["type"], spec["type"]) for name, spec in variables.items()}

    def predicate(self, expr: Any) -> Evaluate:
        return self.typed(expr, "bool")

    def typed(self, expr: Any, wanted: str) -> Evaluate:
        kind, evaluate = self._compile(expr)
        if kind != wanted:
            raise LogosError("INVALID_DOCUMENT", f"{expr!r} is of type {kind}, not {wanted}")
        return evaluate

    def _compile(self, expr: Any) -> tuple[str, Evaluate]:
        if not isinstance(expr, dict):
            return type(expr).__name__, lambda _: expr
        if "var" in expr:
            if expr["var"] not in self.types:
                raise LogosError("INVALID_DOCUMENT", f"there is no variable {expr['var']}")
            index = self.names.index(expr["var"])
            return self.types[expr["var"]], lambda state: state[index]
        op, args = expr["op"], expr["args"]
        count = {"and": None, "or": None, "not": 1, "ite": 3}.get(op, 2)
        if count is not None and len(args) != count:
            raise LogosError("INVALID_DOCUMENT", f"{op} takes {count} arguments")
        if op in ("and", "or", "not", "=>"):
            parts = [self.predicate(a) for a in args]
            if op == "and":
                return "bool", lambda s: all(p(s) for p in parts)
            if op == "or":
                return "bool", lambda s: any(p(s) for p in parts)
            if op == "not":
                return "bool", lambda s: not parts[0](s)
            return "bool", lambda s: not parts[0](s) or parts[1](s)
        if op == "ite":
            condition, (kind, then) = self.predicate(args[0]), self._compile(args[1])
            other = self.typed(args[2], kind)
            return kind, lambda s: then(s) if condition(s) else other(s)
        if op in ("==", "!="):
            kind, left = self._compile(args[0])
            right = self.typed(args[1], kind)
            return "bool", (lambda s: left(s) == right(s)) if op == "==" else (lambda s: left(s) != right(s))
        a, b, apply = self.typed(args[0], "int"), self.typed(args[1], "int"), _NUMBERS[op]
        return ("int" if op in "+-*" else "bool"), lambda s: apply(a(s), b(s))


@dataclass
class Graph:
    """The explored part. ``parent`` holds a shortest way to each state."""

    names: list[str]
    initial: list[State] = field(default_factory=list)
    parent: dict[State, tuple[State, str] | None] = field(default_factory=dict)
    edges: dict[State, list[tuple[str, State]]] = field(default_factory=dict)
    fired: set[str] = field(default_factory=set)
    transitions: int = 0
    depth: int = 0
    exhaustive: bool = True

    def path(self, state: State) -> list[tuple[str | None, dict[str, Any]]]:
        steps: list[tuple[str | None, dict[str, Any]]] = []
        at: State | None = state
        while at is not None:
            link = self.parent[at]
            steps.append((link[1] if link else None, dict(zip(self.names, at, strict=True))))
            at = link[0] if link else None
        return steps[::-1]


def _domain(spec: dict[str, Any]) -> list[Value]:
    if spec["type"] == "bool":
        return [False, True]
    return list(spec["values"]) if spec["type"] == "enum" else list(range(spec["min"], spec["max"] + 1))


def _conjuncts(expr: Any) -> Iterator[Any]:
    if isinstance(expr, dict) and expr.get("op") == "and":
        for part in expr["args"]:
            yield from _conjuncts(part)
    else:
        yield expr


def _initial(model: dict[str, Any], compiler: Compiler, limit: int) -> Iterator[State]:
    domains = {name: _domain(spec) for name, spec in model["variables"].items()}
    for part in _conjuncts(model["init"]):  # `x == 1` fixes x, so the others are all that is left to try
        if isinstance(part, dict) and part.get("op") == "==" and isinstance(part["args"][0], dict) \
                and not isinstance(part["args"][1], dict) and (name := part["args"][0].get("var")) in domains:
            domains[name] = [v for v in domains[name] if v == part["args"][1]]
    size = 1
    for values in domains.values():
        size *= len(values)
    if size > 10 * limit:
        raise LogosError("STATE_LIMIT", f"init leaves {size} assignments to try")
    holds = compiler.predicate(model["init"])
    return (state for state in itertools.product(*domains.values()) if holds(state))


def explore(model: dict[str, Any]) -> tuple[Graph, Compiler]:
    compiler = Compiler(model["variables"])
    names, bounds = compiler.names, model.get("bounds", {})
    limit, deepest = bounds.get("max_states", MAX_STATES), bounds.get("max_depth")
    domains = [frozenset(_domain(spec)) for spec in model["variables"].values()]
    actions = []
    for action in model["actions"]:
        if unknown := set(action["effect"]) - set(names):
            raise LogosError("INVALID_DOCUMENT", f"{action['name']} changes {sorted(unknown)}, which are no variables")
        effects = {names.index(n): compiler.typed(e, compiler.types[n]) for n, e in action["effect"].items()}
        actions.append((action["name"], compiler.predicate(action.get("guard", True)), effects))
    graph = Graph(names)
    graph.initial = list(_initial(model, compiler, limit))
    graph.parent = dict.fromkeys(graph.initial)
    queue = deque((state, 0) for state in graph.initial)
    while queue:
        state, depth = queue.popleft()
        graph.depth = max(graph.depth, depth)
        if deepest is not None and depth >= deepest:
            graph.exhaustive = False
            continue
        out = graph.edges.setdefault(state, [])
        for name, guard, effects in actions:
            if not guard(state):
                continue
            following = tuple(effects[i](state) if i in effects else value for i, value in enumerate(state))
            for value, domain, variable in zip(following, domains, names, strict=True):
                if value not in domain:
                    raise LogosError("OUT_OF_DOMAIN", f"{name} sets {variable} to {value!r}, outside its declared domain")
            graph.fired.add(name)
            graph.transitions += 1
            out.append((name, following))
            if following not in graph.parent:
                graph.parent[following] = (state, name)
                if len(graph.parent) > limit:
                    raise LogosError("STATE_LIMIT", f"more than {limit} states")
                queue.append((following, depth + 1))
    return graph, compiler


def _can_reach(graph: Graph, target: Evaluate) -> set[State]:
    before: dict[State, list[State]] = {}
    for state, out in graph.edges.items():
        for _, following in out:
            before.setdefault(following, []).append(state)
    found = {s for s in graph.parent if target(s)}
    queue = deque(found)
    while queue:
        for state in before.get(queue.popleft(), ()):
            if state not in found:
                found.add(state)
                queue.append(state)
    return found


def check(model: dict[str, Any]) -> Outcome:
    graph, compiler = explore(model)
    statistics = {"states_explored": len(graph.parent), "transitions": graph.transitions, "initial_states": len(graph.initial),
                  "never_enabled": [a["name"] for a in model["actions"] if a["name"] not in graph.fired]}
    if not graph.initial:
        return Outcome(UNKNOWN, error=(VACUOUS, "no state satisfies init, so every property would hold"), statistics=statistics)
    if not graph.transitions:
        return Outcome(UNKNOWN, error=(VACUOUS, "no action is ever enabled, so nothing was checked"), statistics=statistics)

    source, claims, broken = "logos-statemachine", [], []

    def fail(prop: str, kind: str, state: State) -> None:
        broken.append(trace(model["name"], prop, kind, graph.path(state), source=source, minimal=True))
        claims.append(claim(prop, REFUTED))

    order = list(graph.parent)  # breadth-first, so the first hit is a nearest one
    terminal = compiler.predicate(model.get("terminal", False))
    stuck = next((s for s in order if s in graph.edges and not graph.edges[s] and not terminal(s)), None)
    if stuck is None:
        claims.append(claim("deadlock_free", BOUNDED))
    else:
        fail("deadlock_free", "deadlock", stuck)
    for prop in model["properties"]:
        name, holds = prop["name"], compiler.predicate(prop["expr"])
        if prop["kind"] == "invariant":
            bad = next((s for s in order if not holds(s)), None)
            if bad is None:
                claims.append(claim(name, BOUNDED))
            else:
                fail(name, "invariant", bad)
        elif prop["kind"] == "reachable":
            if any(holds(s) for s in order):
                claims.append(claim(name, BOUNDED))
            elif graph.exhaustive:
                fail(name, "unreachable", graph.initial[0])
            else:
                claims.append(claim(name, UNKNOWN, "not reached within the bound"))
        else:
            asked = [s for s in order if compiler.predicate(prop["from"])(s)]
            escapes = _can_reach(graph, holds)
            trapped = next((s for s in asked if s not in escapes), None)
            if not asked:
                claims.append(claim(name, UNKNOWN, f"{VACUOUS}: no reachable state satisfies `from`"))
            elif trapped is None:
                claims.append(claim(name, BOUNDED))
            elif graph.exhaustive:
                fail(name, "unreachable", trapped)
            else:
                claims.append(claim(name, UNKNOWN, "a way out may lie beyond the bound"))
    status = worst(claims)
    error = None
    if stuck is not None:
        error = (VACUOUS, "the model deadlocks in a state that is not terminal")
    elif status == UNKNOWN:
        error = ("INCONCLUSIVE", "; ".join(f"{c['name']}: {c['detail']}" for c in claims if c["status"] == UNKNOWN))
    return Outcome(status, claims=claims, statistics=statistics, error=error,
                   counterexample=min(broken, key=lambda t: len(t["steps"]), default=None),
                   bounds={"depth": graph.depth, "states": len(graph.parent), "exhaustive": graph.exhaustive})


def run(model: dict[str, Any], limits: Limits = Limits()) -> dict[str, Any]:  # noqa: B008
    validate(model, MODEL)

    def go() -> Outcome:
        answer = process.run_python("logos.runners.statemachine", model, limits, prefix="logos-sm-")
        error = tuple(answer["error"]) if answer["error"] is not None else None
        return Outcome(answer["status"], bounds=answer["bounds"], claims=answer["claims"],
                       counterexample=answer["counterexample"], error=error,
                       statistics=answer["statistics"], result=answer["result"])

    return issue(Subject(model["name"], "model", model), Backend("logos-statemachine", __version__, None, process.sandbox()), go)


def _child(_seconds: str, path: str) -> dict[str, Any]:
    try:
        model = json.loads(Path(path).read_text(encoding="utf-8"))
        outcome = check(model)
        return {
            "status": outcome.status, "bounds": outcome.bounds, "claims": list(outcome.claims),
            "counterexample": outcome.counterexample,
            "error": list(outcome.error) if outcome.error is not None else None,
            "statistics": outcome.statistics, "result": outcome.result,
        }
    except LogosError as error:
        return {"fatal": [error.code, str(error)]}
    except MemoryError:
        return {"fatal": ["MEMORY_LIMIT", "statemachine: exceeded memory limit"]}


if __name__ == "__main__":
    print(json.dumps(_child(*sys.argv[1:])))
