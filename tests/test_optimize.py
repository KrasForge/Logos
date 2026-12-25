import itertools
import random
import sys

import pytest
from conftest import claims

from logos.runners import optimize, process
from logos.runners.process import Limits


def solve(kind, **given):
    return optimize.run({"contract": "logos.opt-problem-v1", "name": "t", "kind": kind, **given})


def paths(*elements):
    return [{"id": str(i), "elements": sorted(e)} for i, e in enumerate(elements)]


def items(rows):
    return [{"id": str(n), "value": v, "cost": c} for n, (v, c) in enumerate(rows)]


def test_cutset():
    found = solve("cutset", paths=paths("ab", "bc", "cd"))
    assert found["result"] == {"picked": ["a", "c"], "optimal": True, "method": "exact", "uncuttable": []}
    assert found["status"] == "VERIFIED_BOUNDED"
    assert found["bounds"] == {"paths": 3, "candidates": 4, "method": "exact", "max_items": optimize.MOST_ITEMS}
    assert all(c["status"] == "VERIFIED_BOUNDED" for c in found["claims"])
    trivial = solve("cutset", paths=[])
    assert (trivial["status"], trivial["result"]["method"], trivial["bounds"]["method"]) == ("VERIFIED_BOUNDED", "trivial", "trivial")


def test_a_path_without_elements_cannot_be_cut():
    found = solve("cutset", paths=paths("ab", ""))
    assert (found["status"], found["result"]["uncuttable"], found["result"]["picked"]) == ("REFUTED", ["1"], ["a"])
    assert found["bounds"]["paths"] == 2


def test_greedy_is_not_called_optimal():
    found = solve("cutset", paths=paths("ab", "bc"), exact_limit=2)
    assert (found["status"], found["result"]["method"], found["result"]["optimal"]) == ("UNKNOWN_OR_TIMEOUT", "greedy", False)
    assert claims(found)["cuts_every_path"] == "VERIFIED_BOUNDED"
    assert found["bounds"]["method"] == "greedy" and found["bounds"]["exact_limit"] == 2


def test_knapsack_matches_exhaustive_search():
    rng = random.Random(3)
    for _ in range(60):
        rows, budget = [(rng.randint(-2, 9), rng.randint(0, 6)) for _ in range(rng.randint(0, 8))], rng.randint(0, 15)
        useful = [i for i, (v, _) in enumerate(rows) if v > 0]
        choices = [c for k in range(len(useful) + 1) for c in itertools.combinations(useful, k) if sum(rows[i][1] for i in c) <= budget]
        best = max(sum(rows[i][0] for i in c) for c in choices)
        first = min(c for c in choices if sum(rows[i][0] for i in c) == best)
        assert solve("knapsack", items=items(rows), budget=budget)["result"]["picked"] == [str(i) for i in first], (rows, budget)


def test_numbers_that_clingo_cannot_hold_are_refused():
    found = solve("knapsack", items=items([(2**31 - 1, 1), (1, 1)]), budget=10)
    assert (found["status"], found["error"]["code"]) == ("UNKNOWN_OR_TIMEOUT", "NUMBER_RANGE")
    assert solve("knapsack", items=items([(5, 1)]), budget=10**15)["result"]["picked"] == ["0"]


def test_pareto():
    rows = [{"id": n, "scores": s} for n, s in {"a": {"p": 5.5, "c": 6}, "b": {"p": 5, "c": 6}, "c": {"p": 4, "c": 4}, "twin": {"p": 5.5, "c": 6}, "none": {}}.items()]
    objectives = [{"key": "p", "direction": "max"}, {"key": "c", "direction": "min"}]
    found = solve("pareto", items=rows, objectives=objectives)
    assert found["status"] == "VERIFIED_BOUNDED"
    assert found["bounds"] == {"items": 5, "objectives": 2, "max_items": optimize.MOST_ITEMS}
    assert found["result"]["picked"] == ["a", "c", "twin", "none"]
    assert solve("pareto", items=[], objectives=objectives)["result"]["picked"] == []


def test_knapsack_reports_bounded_status_and_asp_bounds():
    found = solve("knapsack", items=items([(5, 2), (4, 3)]), budget=4)
    assert found["status"] == "VERIFIED_BOUNDED"
    assert all(c["status"] == "VERIFIED_BOUNDED" for c in found["claims"])
    assert found["bounds"] == {"items": 2, "budget": 4, "int_max": optimize.LARGEST, "max_items": optimize.MOST_ITEMS}


def test_ids_have_to_differ():
    assert solve("pareto", items=[{"id": "a"}, {"id": "a"}], objectives=[{"key": "p", "direction": "max"}])["error"]["code"] == "INVALID_DOCUMENT"


def test_sandbox_timeout_and_memory_limits():
    problem = {"contract": "logos.opt-problem-v1", "name": "t", "kind": "cutset", "paths": paths("ab", "bc", "cd")}
    found = optimize.run(problem)
    assert found["backend"]["sandbox"] == process.sandbox() and found["backend"]["sandbox"] != "in-process"
    timed_out = optimize.run(problem, Limits(seconds=0.001))
    assert (timed_out["status"], timed_out["error"]["code"]) == ("UNKNOWN_OR_TIMEOUT", "TIMEOUT")
    capped = optimize.run(problem, Limits(seconds=10, memory_mb=8))
    assert capped["status"] == "UNKNOWN_OR_TIMEOUT"
    assert capped["error"]["code"] in ("MEMORY_LIMIT", "SOLVER_ERROR")


@pytest.mark.integration
def test_agrees_with_audit_core(checkout):
    """LOGOS-002B: the same cut sets and frontiers as audit-core, for every method it has."""
    sys.path.insert(0, str(checkout("audit-core") / "src"))
    from audit_core.logic.mitigation import minimal_cut_set
    from audit_core.logic.pareto import EXPLOIT_OBJECTIVES, pareto_front

    rng = random.Random(7)
    letters = [f"g{i:02}" for i in range(26)]
    for n in range(300):
        alphabet = letters[: rng.choice([4, 8, 12, 26])]
        sets = [set(rng.sample(alphabet, rng.randint(0, 4))) for _ in range(rng.randint(0, 12))]
        theirs, ours = minimal_cut_set(sets), solve("cutset", paths=paths(*sets), exact_limit=20)["result"]
        assert (ours["picked"], ours["optimal"], ours["method"]) == (sorted(theirs.mitigations), theirs.optimal, theirs.method), n
        rows = [{k: rng.choice([0, 1, 2.5, 7]) for k in ("profit", "capital", "detectability") if rng.random() < 0.9} for _ in range(rng.randint(0, 9))]
        found = solve("pareto", items=[{"id": str(i), "scores": r} for i, r in enumerate(rows)],
                      objectives=[{"key": o.key, "direction": "max" if o.maximize else "min"} for o in EXPLOIT_OBJECTIVES])
        assert [rows[int(i)] for i in found["result"]["picked"]] == pareto_front(rows, EXPLOIT_OBJECTIVES)
