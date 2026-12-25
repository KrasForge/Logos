"""Stratified Datalog with negation as failure, and its cross-check against Soufflé.

Harvested from audit-core (logic/datalog.py, equivalence.py, souffle.py, provenance.py). The rules are text and the
facts plain tuples; what they are about is the client's business. Changes: evaluation is deterministic, so the same
input always gives the same provenance, and Soufflé gets interned numbers, so mixed types compare as they do here.
"""

from __future__ import annotations

import csv
import json
import re
import sys
import tempfile
import time
from collections import defaultdict
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .. import __version__, toolchain
from ..contracts import DATALOG, LogosError, validate
from ..counterexample import trace
from ..receipt import BOUNDED, REFUTED, UNKNOWN, Backend, Outcome, Subject, claim, issue, worst
from . import process
from .process import Limits

Const = str | int | float
Row = tuple[Const, ...]
Relations = dict[str, set[Row]]


@dataclass(frozen=True)
class Var:
    name: str


@dataclass(frozen=True)
class Atom:
    pred: str
    args: tuple[Var | Const, ...]

    def variables(self) -> set[str]:
        return {a.name for a in self.args if isinstance(a, Var)}


@dataclass(frozen=True)
class Literal:
    atom: Atom
    negated: bool = False


@dataclass(frozen=True)
class Rule:
    head: Atom
    body: tuple[Literal, ...]

    @property
    def joins(self) -> list[Atom]:
        return [b.atom for b in self.body if not b.negated and b.atom.pred not in BUILTINS]

    @property
    def tests(self) -> list[Literal]:
        return [b for b in self.body if b.negated or b.atom.pred in BUILTINS]


def _ordered(compare: Any) -> Any:
    def holds(a: Const, b: Const) -> bool:
        try:
            return bool(compare(a, b))
        except TypeError:  # a string and a number have no order
            return False
    return holds


BUILTINS = {"lt": _ordered(lambda a, b: a < b), "le": _ordered(lambda a, b: a <= b), "gt": _ordered(lambda a, b: a > b),
            "ge": _ordered(lambda a, b: a >= b), "eq": lambda a, b: a == b, "ne": lambda a, b: a != b}

_TOKEN = re.compile(r'\s+|//[^\n]*|%[^\n]*|("(?:\\.|[^"\\])*"|-?\d+\.\d+|-?\d+|:-|[A-Za-z_]\w*|[(),.!])')
_ESCAPES = {"n": "\n", "t": "\t", "r": "\r"}


class Parser:
    def __init__(self, text: str) -> None:
        self.tokens: list[str] = []
        self.next = self.anonymous = at = 0
        while at < len(text):
            match = _TOKEN.match(text, at)
            if not match:
                raise LogosError("INVALID_RULES", f"unexpected character {text[at]!r} at offset {at}")
            if match[1]:
                self.tokens.append(match[1])
            at = match.end()

    def take(self, *wanted: str) -> str:
        token = self.tokens[self.next] if self.next < len(self.tokens) else "the end"
        if wanted and token not in wanted or token == "the end":
            raise LogosError("INVALID_RULES", f"expected {' or '.join(wanted) or 'more'}, found {token}")
        self.next += 1
        return token

    def term(self) -> Var | Const:
        token = self.take()
        if token.startswith('"'):
            return re.sub(r"\\(.)", lambda m: _ESCAPES.get(m[1], m[1]), token[1:-1], flags=re.S)
        if re.fullmatch(r"-?\d+", token):
            return int(token)
        if re.fullmatch(r"-?\d+\.\d+", token):
            return float(token)
        if token == "_":
            self.anonymous += 1
            return Var(f"_{self.anonymous}")
        if not re.match(r"[A-Za-z_]", token):
            raise LogosError("INVALID_RULES", f"expected a term, found {token}")
        return Var(token) if token[0].isupper() or token[0] == "_" else token

    def atom(self) -> Atom:
        name = self.take()
        if not re.match(r"[A-Za-z_]", name) or name == "not":
            raise LogosError("INVALID_RULES", f"expected a predicate, found {name}")
        self.take("(")
        args = [self.term()]
        while self.take(",", ")") == ",":
            args.append(self.term())
        return Atom(name, tuple(args))

    def literal(self) -> Literal:
        negated = self.tokens[self.next : self.next + 1] in (["!"], ["not"])
        self.next += negated
        return Literal(self.atom(), negated)

    def program(self) -> tuple[list[Atom], list[Rule]]:
        facts, rules = [], []
        while self.next < len(self.tokens):
            head = self.atom()
            if self.take(".", ":-") == ".":
                if head.variables():
                    raise LogosError("INVALID_RULES", f"the fact {render(head)} has a variable")
                facts.append(head)
                continue
            body = [self.literal()]
            while self.take(",", ".") == ",":
                body.append(self.literal())
            rules.append(_safe(Rule(head, tuple(body))))
        return facts, rules


def _safe(rule: Rule) -> Rule:
    bound = set().union(*(a.variables() for a in rule.joins)) if rule.joins else set()
    loose = rule.head.variables() - bound
    for test in rule.tests:
        loose |= test.atom.variables() - bound
        if test.atom.pred in BUILTINS and len(test.atom.args) != 2:
            raise LogosError("INVALID_RULES", f"{test.atom.pred} compares two values: {render(rule)}")
    if loose or rule.head.pred in BUILTINS:
        why = f"{sorted(loose)} not bound by a positive literal" if loose else f"{rule.head.pred} is reserved"
        raise LogosError("INVALID_RULES", f"{why}: {render(rule)}")
    return rule


def render(value: Rule | Atom) -> str:
    if isinstance(value, Rule):
        return f"{render(value.head)} :- " + ", ".join(("!" if b.negated else "") + render(b.atom) for b in value.body)
    return f"{value.pred}({', '.join(a.name if isinstance(a, Var) else _constant(a) for a in value.args)})"


def _constant(value: Const) -> str:
    return f'"{value}"' if isinstance(value, str) else str(value)


@dataclass
class Program:
    facts: Relations
    rules: list[Rule]
    arity: dict[str, int] = field(default_factory=dict)

    @classmethod
    def read(cls, rules: str, facts: dict[str, list[Any]]) -> Program:
        given, parsed = Parser(rules).program()
        relations: Relations = defaultdict(set)
        for name, rows in facts.items():
            relations[name] |= {tuple(row) for row in rows}
        for atom in given:
            relations[atom.pred].add(tuple(a for a in atom.args if not isinstance(a, Var)))
        program = cls(dict(relations), parsed)
        uses = [(name, len(row)) for name, rows in relations.items() for row in rows]
        uses += [(a.pred, len(a.args)) for r in parsed for a in (r.head, *(b.atom for b in r.body)) if a.pred not in BUILTINS]
        for name, count in uses:
            if program.arity.setdefault(name, count) != count or name in BUILTINS:
                raise LogosError("INVALID_RULES", f"{name} is used with {program.arity[name]} and {count} arguments")
        for name in program.arity:
            program.facts.setdefault(name, set())
        return program

    def strata(self) -> list[set[str]]:
        level = dict.fromkeys(self.arity, 0)
        for _ in range(len(level) + 1):
            changed = False
            for rule in self.rules:
                for b in rule.body:
                    if b.atom.pred not in BUILTINS and level[b.atom.pred] + b.negated > level[rule.head.pred]:
                        level[rule.head.pred] = level[b.atom.pred] + b.negated
                        changed = True
            if not changed:
                return [{p for p, at in level.items() if at == n} for n in range(max(level.values(), default=0) + 1)]
        raise LogosError("INVALID_RULES", "negation inside a recursive cycle: the program has no stratified model")


@dataclass
class Model:
    relations: Relations
    because: dict[tuple[str, Row], tuple[Rule, list[tuple[str, Row]]]]

    def rows(self, name: str) -> list[Row]:
        return _sorted(self.relations.get(name, set()))

    def leaves(self, name: str, row: Row) -> list[str]:
        """The given facts that a derived tuple rests on."""
        found, todo, seen = set(), [(name, row)], set()
        while todo:
            at = todo.pop()
            if at in seen:
                continue
            seen.add(at)
            if at in self.because:
                todo += self.because[at][1]
            else:
                found.add(render(Atom(*at)))
        return sorted(found)


def _sorted(rows: set[Row]) -> list[Row]:
    return sorted(rows, key=lambda row: tuple(repr(v) for v in row))


def solve(program: Program) -> Model:
    """The least model, stratum by stratum, semi-naive: each new tuple uses one of the round before."""
    model = Model({k: set(v) for k, v in program.facts.items()}, {})
    known = model.relations

    def derive(rule: Rule, fresh: int | None, delta: dict[str, set[Row]]) -> list[tuple[Row, list[tuple[str, Row]]]]:
        found: list[tuple[Row, list[tuple[str, Row]]]] = []
        joins, tests = rule.joins, rule.tests

        def step(i: int, bound: dict[str, Const], used: list[tuple[str, Row]]) -> None:
            if i == len(joins):
                for test in tests:
                    values = _ground(test.atom, bound)
                    holds = BUILTINS[test.atom.pred](*values) if test.atom.pred in BUILTINS else values in known[test.atom.pred]
                    if holds == test.negated:
                        return
                found.append((_ground(rule.head, bound), used))
                return
            for row in _sorted(delta[joins[i].pred] if i == fresh else known[joins[i].pred]):
                extended = dict(bound)
                if all(extended.setdefault(p.name, v) == v if isinstance(p, Var) else p == v
                       for p, v in zip(joins[i].args, row, strict=True)):
                    step(i + 1, extended, [*used, (joins[i].pred, row)])

        step(0, {}, [])
        return found

    for stratum in program.strata():
        rules = [r for r in program.rules if r.head.pred in stratum]
        delta: dict[str, set[Row]] | None = None
        while delta is None or any(delta.values()):
            following: dict[str, set[Row]] = defaultdict(set)
            for rule in rules:
                rounds: list[int | None] = [None] if delta is None else [i for i, a in enumerate(rule.joins) if delta.get(a.pred)]
                for fresh in rounds:
                    for row, used in derive(rule, fresh, delta or {}):
                        if row not in known[rule.head.pred]:
                            known[rule.head.pred].add(row)
                            following[rule.head.pred].add(row)
                            model.because[rule.head.pred, row] = (rule, used)
            delta = following
    return model


def _ground(atom: Atom, bound: dict[str, Const]) -> Row:
    return tuple(bound[a.name] if isinstance(a, Var) else a for a in atom.args)


def souffle_program(program: Program, outputs: list[str]) -> tuple[str, list[Const]]:
    """The same program for Soufflé. Constants become numbers, and a comparison the table of the pairs it holds for."""
    numbers: dict[Const, int] = {}
    atoms = [a for r in program.rules for a in (r.head, *(b.atom for b in r.body))]
    for value in [v for name in sorted(program.facts) for row in _sorted(program.facts[name]) for v in row] + \
                 [v for a in atoms for v in a.args if not isinstance(v, Var)]:
        numbers.setdefault(value, len(numbers))

    def atom(a: Atom) -> str:
        return f"r_{a.pred}({', '.join(f'v{x.name}' if isinstance(x, Var) else str(numbers[x]) for x in a.args)})"

    used = {a.pred for a in atoms} & BUILTINS.keys()
    lines = [f".decl r_{n}({', '.join(f'x{i}:number' for i in range(k))})" for n, k in {**program.arity, **dict.fromkeys(sorted(used), 2)}.items()]
    lines += [f"r_{n}({', '.join(str(numbers[v]) for v in row)})." for n in sorted(program.facts) for row in _sorted(program.facts[n])]
    lines += [f"r_{n}({i}, {j})." for n in sorted(used) for a, i in numbers.items() for b, j in numbers.items() if BUILTINS[n](a, b)]
    lines += [f"{atom(r.head)} :- " + ", ".join(("!" if b.negated else "") + atom(b.atom) for b in r.body) + "." for r in program.rules]
    lines += [f".output r_{n}" for n in outputs]
    return "\n".join(lines) + "\n", list(numbers)


def _souffle_run(text: str, constants: list[Const], outputs: list[str], limits: Limits) -> Relations:
    with tempfile.TemporaryDirectory(prefix="logos-souffle-") as directory:
        work = Path(directory)
        (work / "program.dl").write_text(text, encoding="utf-8")
        # Its preprocessor is not needed, and it would look for a program outside the sandbox.
        done = process.run([toolchain.find("souffle"), "--no-preprocessor", "-w", "-D", work, work / "program.dl"], work, limits)
        if done.returncode != 0:
            raise LogosError("SOLVER_ERROR", f"souffle: {done.stderr[-2000:]}")
        found = {}
        for name in outputs:
            with open(work / f"r_{name}.csv", encoding="utf-8", newline="") as stream:
                found[name] = {tuple(constants[int(v)] for v in row) for row in csv.reader(stream, delimiter="\t")}
        return found


def souffle(program: Program, outputs: list[str], limits: Limits) -> Relations:
    text, constants = souffle_program(program, outputs)
    return _souffle_run(text, constants, outputs, limits)


def _eval_in_process(document: dict[str, Any]) -> dict[str, Any]:
    outputs: list[str] = document["outputs"]
    expected: Relations = {name: {tuple(r) for r in rows} for name, rows in document["expected"].items()}
    program = Program.read(document["rules"], document["facts"])
    if missing := [n for n in outputs if n not in program.arity]:
        raise LogosError("INVALID_DOCUMENT", f"no rule or fact mentions {', '.join(missing)}")
    model = solve(program)
    derived = {name: model.relations[name] for name in outputs}
    extra_leaves: dict[str, list[str]] = {}
    for name in outputs:
        extra = _sorted(derived[name] - expected[name])
        if extra:
            extra_leaves[name] = model.leaves(name, extra[0])
    mechanisms = document.get("missing_mechanisms", {})
    defects = [{"kind": m["kind"], "subject": str(row[0]), "message": m["message"], "because": model.leaves(name, row)}
               for name, m in mechanisms.items() for row in model.rows(name)]
    souffle_dl, souffle_constants = souffle_program(program, outputs)
    return {
        "derived": {n: [list(r) for r in model.rows(n)] for n in outputs},
        "extra_leaves": extra_leaves,
        "missing_mechanisms": sorted(defects, key=lambda d: (d["kind"], d["subject"])),
        "souffle_dl": souffle_dl,
        "souffle_constants": souffle_constants,
        "facts": sum(map(len, program.facts.values())),
        "rules": len(program.rules),
    }


def check(document: dict[str, Any], limits: Limits) -> Outcome:
    outputs: list[str] = document["outputs"]
    expected: Relations = {name: {tuple(r) for r in rows} for name, rows in document["expected"].items()}
    if set(expected) != set(outputs):
        raise LogosError("INVALID_DOCUMENT", "expected must name exactly the outputs")
    if not any(expected.values()):
        raise LogosError("VACUOUS_SPEC_ERROR", "no output is expected to hold anything, so rules that derive nothing would pass")
    started = time.monotonic()
    evaluated = process.run_python("logos.runners.datalog", document, limits, prefix="logos-datalog-")
    derived: Relations = {name: {tuple(r) for r in rows} for name, rows in evaluated["derived"].items()}
    extra_leaves: dict[str, list[str]] = evaluated["extra_leaves"]

    claims: list[dict[str, Any]] = []
    differences: list[tuple[str, str, list[Row], list[Row]]] = []

    def compare(what: str, found: Relations, wanted: Relations) -> None:
        wrong = [(n, _sorted(wanted[n] - found.get(n, set())), _sorted(found.get(n, set()) - wanted[n])) for n in outputs
                 if found.get(n, set()) != wanted[n]]
        claims.append(claim(what, REFUTED if wrong else BOUNDED, "; ".join(f"{n}: {len(m)} missing, {len(u)} unexpected" for n, m, u in wrong)))
        differences.extend((what, n, m, u) for n, m, u in wrong)

    compare("matches_golden", derived, expected)
    error = None
    remaining = limits.seconds - (time.monotonic() - started)
    try:
        if remaining <= 0:
            raise LogosError("TIMEOUT", f"souffle: no time left within {limits.seconds:g} s")
        souffle_out = _souffle_run(evaluated["souffle_dl"], evaluated["souffle_constants"], outputs, Limits(remaining, limits.memory_mb))
        compare("souffle_agrees", souffle_out, derived)
    except LogosError as problem:
        claims.append(claim("souffle_agrees", UNKNOWN, f"{problem.code}: {problem}"))
        error = (problem.code, str(problem))
    for engine, relations in sorted(document.get("observed", {}).items()):
        compare(f"{engine}_agrees", {n: {tuple(r) for r in rows} for n, rows in relations.items()}, derived)

    silent = [n for n in outputs if expected[n] and not derived[n]]
    if silent:
        error = ("EMPTY_RELATION_REGRESSION", f"{', '.join(silent)}: derives nothing, which looks like a clean result and is a broken rule")
    counterexample = None
    if differences:
        what, name, absent, extra = min(differences, key=lambda d: (len(d[2]) + len(d[3]), d[1]))
        state = {"output": name, "missing": [list(r) for r in absent[:5]], "unexpected": [list(r) for r in extra[:5]],
                 "because": extra_leaves.get(name, []) if extra and extra[0] in derived[name] else []}
        counterexample = trace(document["name"], what, "relation", [(None, state)], source="logos-datalog")
    status = worst(claims)
    return Outcome(status, bounds={"facts": evaluated["facts"]}, claims=claims, counterexample=counterexample,
                   error=error if status != BOUNDED else None, statistics={"rules": evaluated["rules"], "derived": sum(map(len, derived.values()))},
                   result={"derived": evaluated["derived"], "missing_mechanisms": evaluated["missing_mechanisms"]})


def run(document: dict[str, Any], limits: Limits = Limits()) -> dict[str, Any]:  # noqa: B008
    validate(document, DATALOG)
    digest = toolchain.entry_digest("souffle") if toolchain.available("souffle") else None
    backend = Backend("logos-datalog+souffle", f"{__version__}+{toolchain.lock()['souffle']['version']}", digest, process.sandbox())
    return issue(Subject(document["name"], "datalog", document), backend, lambda: check(document, limits))


def _child(_seconds: str, path: str) -> dict[str, Any]:
    try:
        return _eval_in_process(json.loads(Path(path).read_text(encoding="utf-8")))
    except LogosError as error:
        return {"fatal": [error.code, str(error)]}
    except MemoryError:
        return {"fatal": ["MEMORY_LIMIT", "datalog: exceeded memory limit"]}


if __name__ == "__main__":
    print(json.dumps(_child(*sys.argv[1:])))
