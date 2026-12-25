"""Finite optimization with Clingo: smallest cut sets, budgeted selection and Pareto frontiers.

Harvested from audit-core (logic/mitigation.py, logic/pareto.py, logic/asp/economic_portfolio.lp). Among equally good
answers the first in the order of the input is taken, so the same problem always has the same answer.
"""

from __future__ import annotations

import json
import sys
import time
from collections import Counter
from pathlib import Path
from typing import Any

import clingo

from ..contracts import OPT, LogosError, validate
from ..counterexample import trace
from ..receipt import BOUNDED, REFUTED, UNKNOWN, Backend, Outcome, Subject, claim, issue, worst
from . import process
from .process import Limits

LARGEST = 2**31 - 1  # Clingo's numbers
MOST_ITEMS = 2000

CUTSET = """
{ pick(E) : in(_, E) }.
:- path(P), not pick(E) : in(P, E).
#const most = 0.
:- limited, #count { E : pick(E) } > most.
#minimize { 1,E : pick(E), not limited }.
"""
KNAPSACK = """
{ pick(I) : item(I, _, _) }.
:- #sum { C,I : pick(I), item(I, _, C) } > B, budget(B).
#const least = 0.
:- limited, #sum { V,I : pick(I), item(I, V, _) } < least.
#maximize { V,I : pick(I), item(I, V, _), not limited }.
"""
PARETO = """
better(I, J) :- rank(I, K, A), rank(J, K, B), A > B.
dominated(J) :- better(I, J), not better(J, I).
"""


class Asp:
    def __init__(self, program: str, facts: list[str], deadline: float, constants: tuple[str, ...] = ()) -> None:
        self.messages: list[str] = []
        self.deadline = deadline
        self.control = clingo.Control(list(constants), logger=lambda _, text: self.messages.append(text))
        try:
            self.control.add("base", [], program + "\n".join(facts))
            self.control.ground([("base", [])])
        except RuntimeError as error:
            raise LogosError("SOLVER_ERROR", f"clingo: {error} {' '.join(self.messages)[:1000]}") from error

    def solve(self, assumptions: list[tuple[clingo.Symbol, bool]] | None = None) -> tuple[list[clingo.Symbol], bool] | None:
        """The last model and whether it is proven best; None when there is none."""
        found: list[tuple[list[clingo.Symbol], bool]] = []
        with self.control.solve(assumptions=assumptions or [], async_=True,
                                on_model=lambda m: found.append((list(m.symbols(atoms=True)), bool(m.optimality_proven)))) as handle:
            if not handle.wait(max(0.0, self.deadline - time.monotonic())):
                handle.cancel()
                raise LogosError("TIMEOUT", "clingo: no answer in time")
            done = handle.get()
        if done.unsatisfiable or not found:
            return None
        return found[-1][0], bool(done.exhausted)


def _picked(symbols: list[clingo.Symbol]) -> list[int]:
    return sorted(s.arguments[0].number for s in symbols if s.name == "pick")


def _first(program: str, facts: list[str], count: int, constant: str, deadline: float) -> list[int]:
    """Of all answers as good as the best, the first in lexicographic order of the input."""
    asp = Asp(program, [*facts, "limited."], deadline, ("-c", constant))
    fixed: list[tuple[clingo.Symbol, bool]] = []
    known = _picked((asp.solve() or ([], False))[0])
    for i in range(count):
        want = (clingo.Function("pick", [clingo.Number(i)]), True)
        if i in known and all(k in known for k, (_, on) in enumerate(fixed) if on):
            fixed.append(want)
            continue
        better = asp.solve([*fixed, want])
        if better is not None:
            known = _picked(better[0])
        fixed.append((want[0], better is not None))
    return [i for i, (_, on) in enumerate(fixed) if on]


def _best(program: str, facts: list[str], deadline: float) -> list[int]:
    answer = Asp(program, facts, deadline).solve()
    if answer is None or not answer[1]:
        raise LogosError("SOLVER_ERROR", "clingo has not proven an optimum")
    return _picked(answer[0])


def _greedy(paths: list[set[str]]) -> list[str]:
    chosen, remaining = [], paths
    while remaining:
        counts = Counter(e for path in remaining for e in path)
        best = max(counts, key=lambda e: (counts[e], e))
        chosen.append(best)
        remaining = [p for p in remaining if best not in p]
    return sorted(chosen)


def cutset(problem: dict[str, Any], deadline: float) -> Outcome:
    paths = [(p["id"], set(p["elements"])) for p in problem["paths"]]
    open_paths = [name for name, elements in paths if not elements]
    closed = [elements for _, elements in paths if elements]
    candidates = sorted(set().union(*closed)) if closed else []
    limit = problem.get("exact_limit")
    if not closed:
        picked, method = [], "trivial"
    elif limit is not None and len(candidates) > limit:
        picked, method = _greedy(closed), "greedy"
    else:
        number = {e: i for i, e in enumerate(candidates)}
        facts = [f"path({n})." for n in range(len(closed))] + [f"in({n},{number[e]})." for n, p in enumerate(closed) for e in sorted(p)]
        size = len(_best(CUTSET, facts, deadline))
        picked, method = [candidates[i] for i in _first(CUTSET, facts, len(candidates), f"most={size}", deadline)], "exact"
    if not all(path & set(picked) for path in closed):
        raise LogosError("SOLVER_ERROR", "the answer of the solver does not cut every path")
    exact = method != "greedy"
    bounds: dict[str, Any] = {
        "paths": len(problem["paths"]),
        "candidates": len(candidates),
        "method": method,
        "max_items": MOST_ITEMS,
        **({"exact_limit": limit} if limit is not None else {}),
    }
    claims = [claim("cuts_every_path", REFUTED if open_paths else BOUNDED), claim("no_smaller_set", BOUNDED if exact else UNKNOWN, "" if exact else "greedy")]
    status = worst(claims)
    run = trace(problem["name"], "cuts_every_path", "witness", [(None, {"path": open_paths[0], "elements": []})], source="clingo", minimal=True) if open_paths else None
    return Outcome(status, bounds=bounds, claims=claims, counterexample=run, error=("INCONCLUSIVE", "the set cuts every path, but a smaller one may exist") if status == UNKNOWN else None,
                   result={"picked": picked, "optimal": exact, "method": method, "uncuttable": open_paths})


def knapsack(problem: dict[str, Any], deadline: float) -> Outcome:
    items = [i for i in problem["items"] if i.get("value", 0) > 0]
    budget = problem["budget"]
    if max(sum(i["value"] for i in items), sum(i.get("cost", 0) for i in items)) > LARGEST:
        raise LogosError("NUMBER_RANGE", f"the values or costs add up to more than {LARGEST}; use a coarser unit")
    facts = [f"budget({min(budget, LARGEST)})."] + [f"item({n},{i['value']},{i.get('cost', 0)})." for n, i in enumerate(items)]
    picked: list[int] = []
    if items:
        best = sum(items[i]["value"] for i in _best(KNAPSACK, facts, deadline))
        picked = _first(KNAPSACK, facts, len(items), f"least={best}", deadline)
        if sum(items[i]["value"] for i in picked) != best or sum(items[i].get("cost", 0) for i in picked) > budget:
            raise LogosError("SOLVER_ERROR", "the answer of the solver does not fit the problem")
    chosen = [items[i] for i in picked]
    bounds = {"items": len(problem["items"]), "budget": budget, "int_max": LARGEST, "max_items": MOST_ITEMS}
    return Outcome(BOUNDED, bounds=bounds, claims=[claim("within_budget", BOUNDED), claim("no_better_selection", BOUNDED)],
                   result={"picked": [i["id"] for i in chosen], "value": sum(i["value"] for i in chosen), "cost": sum(i.get("cost", 0) for i in chosen)})


def pareto(problem: dict[str, Any], deadline: float) -> Outcome:
    items = problem["items"]
    facts = []
    for k, objective in enumerate(problem["objectives"]):  # only the order counts, so any number becomes its rank
        scores = [i.get("scores", {}).get(objective["key"], 0) for i in items]
        ranks = {v: r for r, v in enumerate(sorted(set(scores), reverse=objective["direction"] == "min"))}
        facts += [f"rank({n},{k},{ranks[v]})." for n, v in enumerate(scores)]
    answer = Asp(PARETO, facts, deadline).solve()
    if answer is None:
        raise LogosError("SOLVER_ERROR", "clingo has no answer")
    dominated = {s.arguments[0].number for s in answer[0] if s.name == "dominated"}
    bounds = {"items": len(items), "objectives": len(problem["objectives"]), "max_items": MOST_ITEMS}
    return Outcome(BOUNDED, bounds=bounds, claims=[claim("exactly_the_undominated", BOUNDED)], result={"picked": [i["id"] for n, i in enumerate(items) if n not in dominated]})


def _solve(problem: dict[str, Any], deadline: float) -> Outcome:
    entries = problem.get("items") or problem.get("paths") or []
    if len(entries) > MOST_ITEMS:
        raise LogosError("INVALID_DOCUMENT", f"more than {MOST_ITEMS} entries")
    if len({e["id"] for e in entries}) != len(entries):
        raise LogosError("INVALID_DOCUMENT", "the ids are not unique")
    return {"cutset": cutset, "knapsack": knapsack, "pareto": pareto}[problem["kind"]](problem, deadline)


def run(problem: dict[str, Any], limits: Limits = Limits()) -> dict[str, Any]:  # noqa: B008
    validate(problem, OPT)
    entries = problem.get("items") or problem.get("paths") or []

    def solve() -> Outcome:
        if len(entries) > MOST_ITEMS:
            raise LogosError("INVALID_DOCUMENT", f"more than {MOST_ITEMS} entries")
        if len({e["id"] for e in entries}) != len(entries):
            raise LogosError("INVALID_DOCUMENT", "the ids are not unique")
        answer = process.run_python("logos.runners.optimize", problem, limits, prefix="logos-clingo-")
        error = tuple(answer["error"]) if answer["error"] is not None else None
        return Outcome(answer["status"], bounds=answer["bounds"], claims=answer["claims"],
                       counterexample=answer["counterexample"], error=error,
                       statistics=answer["statistics"], result=answer["result"])

    return issue(Subject(problem["name"], "optimization", problem), Backend("clingo", clingo.__version__, None, process.sandbox()), solve)


def _child(seconds: str, path: str) -> dict[str, Any]:
    try:
        problem = json.loads(Path(path).read_text(encoding="utf-8"))
        outcome = _solve(problem, time.monotonic() + float(seconds))
        return {
            "status": outcome.status, "bounds": outcome.bounds, "claims": list(outcome.claims),
            "counterexample": outcome.counterexample,
            "error": list(outcome.error) if outcome.error is not None else None,
            "statistics": outcome.statistics, "result": outcome.result,
        }
    except LogosError as error:
        return {"fatal": [error.code, str(error)]}
    except MemoryError:
        return {"fatal": ["MEMORY_LIMIT", "clingo: exceeded memory limit"]}


if __name__ == "__main__":
    print(json.dumps(_child(*sys.argv[1:])))
