"""Z3 on SMT-LIB 2 text, in a process of its own.

The text describes a system with ``assert`` and names what must not happen: a Boolean constant whose name starts with
``violation``. One that starts with ``probe`` must be possible; it shows that the description is not empty talk.

A model in Python (``models/oikos``) builds the same from the real files of another repository.
"""

from __future__ import annotations

import importlib.util
import json
import re
import sys
import tempfile
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import yaml
import z3

from .. import toolchain
from ..contracts import LogosError, file_digest
from ..counterexample import trace
from ..receipt import BOUNDED, PROVEN, REFUTED, UNKNOWN, Backend, Outcome, Subject, claim, issue, worst
from . import process
from .process import Limits

ALLOWED = {"set-logic", "set-info", "declare-const", "declare-fun", "declare-sort", "declare-datatype", "declare-datatypes",
           "define-const", "define-fun", "define-fun-rec", "define-sort", "assert"}
_LEX = re.compile(r';[^\n]*|"(?:[^"]|"")*"|\|[^|]*\||[()]|[^\s()";|]+|\s+')


@dataclass
class Problem:
    """What a model in Python returns. ``never`` must have no solution, ``possible`` must have one."""

    assumptions: Sequence[Any] = ()
    never: Sequence[tuple[str, Any]] = ()
    possible: Sequence[tuple[str, Any]] = ()
    facts: Sequence[tuple[str, bool, str]] = ()  # name, whether it holds, why not
    files: dict[str, str] = field(default_factory=dict)
    bounds: dict[str, Any] | None = None
    witness: Callable[[Any], dict[str, Any]] | None = None


class Sources:
    """Reads files of the other repository and remembers their digests."""

    def __init__(self, root: Path) -> None:
        self.root = root
        self.files: dict[str, str] = {}

    def read(self, path: str) -> str:
        self.files[path] = file_digest(self.root / path)
        return (self.root / path).read_text(encoding="utf-8")

    def objects(self, path: str) -> list[dict[str, Any]]:
        return [o for o in yaml.safe_load_all(self.read(path)) if isinstance(o, dict) and "kind" in o]


def commands(text: str) -> list[str]:
    """The commands at the top. Others than declarations are refused: Z3 can also read and write files."""
    depth, found, fresh = 0, [], False
    for token in _LEX.findall(text):
        if token.isspace() or token.startswith(";"):
            continue
        if fresh:
            found.append(token)
            fresh = False
        elif depth == 0 and token != "(":
            raise LogosError("INVALID_DOCUMENT", f"unexpected {token[:50]} outside a command")
        fresh = token == "(" and depth == 0
        depth += (token == "(") - (token == ")")
    if depth or fresh:
        raise LogosError("INVALID_DOCUMENT", "the parentheses do not match")
    if other := sorted(set(found) - ALLOWED):
        raise LogosError("INVALID_DOCUMENT", f"these commands are not allowed: {', '.join(other)[:200]}")
    return found


def run(name: str, text: str, limits: Limits = Limits(), files: dict[str, str] | None = None) -> dict[str, Any]:  # noqa: B008
    backend = Backend("z3", z3.get_version_string(), None, process.sandbox())
    return issue(Subject(name, "smt", None if files else text, files or {}), backend, lambda: check(name, text, limits))


def run_file(path: Path, limits: Limits = Limits()) -> dict[str, Any]:  # noqa: B008
    return run(path.stem, path.read_text(encoding="utf-8"), limits, {path.name: file_digest(path)})


def run_model(path: Path, root: Path, limits: Limits = Limits(process.LONG)) -> dict[str, Any]:  # noqa: B008
    """Prove a model in Python against a checkout. Only for models of this repository: they are programs."""
    path, root = path.resolve(), root.resolve()
    files = {path.name: file_digest(path)}
    backend = Backend("z3", z3.get_version_string(), None, process.sandbox())

    def go() -> Outcome:
        if not root.is_dir():
            raise LogosError("UPSTREAM_UNAVAILABLE", f"there is no checkout at {root}")
        return _outcome(path.stem, _call(["--model", path, root], limits, (path.parent, root)))

    return issue(Subject(path.stem, "policy", path.stem, files), backend, go)


def check(name: str, text: str, limits: Limits) -> Outcome:
    commands(text)
    return _outcome(name, _call(["--text", "input.smt2"], limits, text=text))


def _call(arguments: list[str | Path], limits: Limits, visible: Sequence[Path] = (), text: str = "") -> dict[str, Any]:
    with tempfile.TemporaryDirectory(prefix="logos-z3-") as directory:
        work = Path(directory)
        (work / "input.smt2").write_text(text, encoding="utf-8")
        command = [sys.executable, "-I", "-m", "logos.runners.smt", str(int(limits.seconds * 1000)), *arguments]
        # A model may need a solver of its own (OPA), from the same place.
        done = process.run(command, work, limits, visible=visible, env={"LOGOS_TOOLCHAIN": str(toolchain.home().absolute())})
    try:
        answer: dict[str, Any] = json.loads(done.stdout)
    except ValueError:
        raise LogosError("SOLVER_ERROR", f"z3: {done.stderr[-2000:]}") from None
    if "error" in answer:
        raise LogosError(*answer["error"])
    return answer


def _outcome(name: str, answer: dict[str, Any]) -> Outcome:
    bounds, claims, runs = answer["bounds"], [], []
    for prop, verdict, detail, model in answer["checks"]:
        status = {"holds": BOUNDED if bounds else PROVEN, "broken": REFUTED}.get(verdict, UNKNOWN)
        claims.append(claim(prop, status, detail))
        if status == REFUTED:
            runs.append(trace(name, prop, "witness" if model else "unreachable", [(None, model or {"why": detail})], source="z3"))
    status = worst(claims)
    # Something that gets through says more than something that is missing. The model lists what matters most first.
    best = next((r for r in runs if r["kind"] == "witness"), runs[0] if runs else None)
    return Outcome(status, bounds=bounds, claims=claims, counterexample=best, result={"upstream": answer["files"]} if answer["files"] else None,
                   error=("TIMEOUT", "z3 has not decided every property") if status == UNKNOWN else None, statistics={"statements": len(claims)})


def _decide(problem: Problem, milliseconds: int) -> dict[str, Any]:
    if not problem.never and not problem.facts:
        return {"error": ["VACUOUS_SPEC_ERROR", "nothing is said to be impossible"]}
    solver = z3.Solver()
    solver.set("timeout", max(1, int(milliseconds * 0.9 / (len(problem.never) + len(problem.possible) + 1))))
    solver.add(*problem.assumptions)
    if (alone := solver.check()) != z3.sat:
        if alone == z3.unsat:
            return {"error": ["VACUOUS_SPEC_ERROR", "the assumptions contradict each other, so anything would follow"]}
        return {"error": ["TIMEOUT", "z3 cannot decide the assumptions"]}
    checks: list[tuple[str, str, str, Any]] = [(name, "holds" if ok else "broken", "" if ok else why, None) for name, ok, why in problem.facts]
    for terms, good in ((problem.never, z3.unsat), (problem.possible, z3.sat)):
        for name, term in terms:
            verdict = solver.check(term)
            model = None
            if verdict == z3.sat and good == z3.unsat:
                found = solver.model()
                model = problem.witness(found) if problem.witness else {str(d): str(found[d]) for d in sorted(found.decls(), key=str) if d.arity() == 0}
            checks.append((name, "unknown" if verdict == z3.unknown else "holds" if verdict == good else "broken",
                           "" if verdict == good else "undecided" if verdict == z3.unknown else "there is a way" if model else "this is not possible", model))
    return {"checks": checks, "bounds": problem.bounds, "files": problem.files}


def _from_text(path: str) -> Problem:
    assertions = list(z3.parse_smt2_file(path))
    names: dict[str, Any] = {}
    todo, seen = list(assertions), set()
    while todo:
        term = todo.pop()
        if term.get_id() in seen:
            continue
        seen.add(term.get_id())
        if z3.is_const(term) and z3.is_bool(term) and str(term).startswith(("violation", "probe")):
            names[str(term)] = term
        todo += [term.body()] if z3.is_quantifier(term) else term.children()
    if not any(n.startswith("violation") for n in names):
        raise LogosError("INVALID_DOCUMENT", "no assertion mentions a Boolean constant named violation...")
    ordered = sorted(names.items())
    return Problem(assertions, [x for x in ordered if x[0].startswith("violation")], [x for x in ordered if x[0].startswith("probe")],
                   witness=lambda model: {str(d): str(model[d]) for d in model.decls() if str(d) not in names})


def _from_model(path: str, root: str) -> Problem:
    spec = importlib.util.spec_from_file_location("model", path)
    if spec is None or spec.loader is None:
        raise LogosError("INVALID_DOCUMENT", f"{path} is no model")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    problem: Problem = module.problem(Path(root))
    return problem


def _child(milliseconds: str, kind: str, *arguments: str) -> dict[str, Any]:
    try:
        return _decide((_from_model if kind == "--model" else _from_text)(*arguments), int(milliseconds))
    except LogosError as error:
        return {"error": [error.code, str(error)]}
    except z3.Z3Exception as error:
        return {"error": ["INVALID_DOCUMENT", str(error)[:1000]]}


if __name__ == "__main__":
    print(json.dumps(_child(*sys.argv[1:])))
