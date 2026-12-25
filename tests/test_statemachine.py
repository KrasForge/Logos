import copy
import random

import pytest
from conftest import claims, fixture

from logos.runners import process, statemachine, tla
from logos.runners.process import Limits

TURNSTILE = fixture("model_turnstile.json")


def var(name):
    return {"var": name}


def op(name, *args):
    return {"op": name, "args": list(args)}


def changed(**more):
    return {**copy.deepcopy(TURNSTILE), **more}


def test_every_state_is_visited():
    found = statemachine.run(TURNSTILE)
    assert claims(found) == {"deadlock_free": "VERIFIED_BOUNDED", "paid": "VERIFIED_BOUNDED"}
    assert found["bounds"] == {"depth": 5, "states": 11, "exhaustive": True}


def test_the_counterexample_is_a_shortest_one():
    found = statemachine.run(changed(properties=[{"name": "poor", "kind": "invariant", "expr": op("<", var("coins"), 2)}]))
    assert [s["action"] for s in found["counterexample"]["steps"]] == [None, "coin", "coin"]
    assert found["counterexample"]["minimal"]


def test_reachable_and_can_reach():
    ask = [{"name": "off", "kind": "reachable", "expr": op("==", var("state"), "off")},
           {"name": "never", "kind": "reachable", "expr": op("and", var("open"), op("==", var("coins"), 0))},
           {"name": "way_out", "kind": "can_reach", "from": True, "expr": op("==", var("state"), "off")},
           {"name": "way_back", "kind": "can_reach", "from": op("==", var("state"), "off"), "expr": op("==", var("state"), "on")},
           {"name": "empty", "kind": "can_reach", "from": op("==", var("coins"), -1), "expr": True}]
    assert claims(statemachine.run(changed(properties=ask))) == {
        "deadlock_free": "VERIFIED_BOUNDED", "off": "VERIFIED_BOUNDED", "never": "REFUTED", "way_out": "VERIFIED_BOUNDED", "way_back": "REFUTED", "empty": "UNKNOWN_OR_TIMEOUT"}


def test_a_bound_is_never_a_refutation():
    ask = [{"name": "rich", "kind": "reachable", "expr": op("==", var("coins"), 3)}, {"name": "out", "kind": "can_reach", "from": True, "expr": op("==", var("state"), "off")}]
    found = statemachine.run(changed(properties=ask, bounds={"max_depth": 1}))
    assert (claims(found)["rich"], found["status"], found["bounds"]["exhaustive"]) == ("UNKNOWN_OR_TIMEOUT", "UNKNOWN_OR_TIMEOUT", False)
    assert statemachine.run(changed(bounds={"max_states": 2}))["error"]["code"] == "STATE_LIMIT"


@pytest.mark.parametrize(("change", "code"), [
    ({"init": False}, "VACUOUS_SPEC_ERROR"), ({"actions": []}, "VACUOUS_SPEC_ERROR"),
    ({"init": op("==", var("coins"), "a")}, "INVALID_DOCUMENT"), ({"init": var("nothing")}, "INVALID_DOCUMENT"), ({"init": 1}, "INVALID_DOCUMENT"),
    ({"actions": [{"name": "a", "effect": {"coins": op("-", var("coins"), 1)}}]}, "OUT_OF_DOMAIN"),
    ({"actions": [{"name": "a", "effect": {"other": 1}}]}, "INVALID_DOCUMENT"), ({"init": op("not", True, True)}, "INVALID_DOCUMENT")])
def test_nothing_passes_that_says_nothing(change, code):
    found = statemachine.run(changed(**change))
    assert (found["status"], found["error"]["code"]) == ("UNKNOWN_OR_TIMEOUT", code)


def test_a_deadlock_is_refuted_as_vacuous():
    model = changed()
    del model["terminal"]
    model["actions"][2]["guard"] = op("and", op("not", var("open")), op("==", var("state"), "on"))
    found = statemachine.run(model)
    assert (found["status"], found["error"]["code"], found["counterexample"]["kind"]) == ("REFUTED", "VACUOUS_SPEC_ERROR", "deadlock")


def test_sandbox_timeout_and_memory_limits():
    found = statemachine.run(TURNSTILE)
    assert found["backend"]["sandbox"] == process.sandbox() and found["backend"]["sandbox"] != "in-process"
    huge = {
        "contract": "logos.model-v1", "name": "big",
        "variables": {"a": {"type": "int", "min": 0, "max": 200}, "b": {"type": "int", "min": 0, "max": 200}},
        "init": op("and", op("==", var("a"), 0), op("==", var("b"), 0)),
        "actions": [
            {"name": "inc_a", "guard": op("<", var("a"), 200), "effect": {"a": op("+", var("a"), 1)}},
            {"name": "inc_b", "guard": op("<", var("b"), 200), "effect": {"b": op("+", var("b"), 1)}},
        ],
        "terminal": op("and", op("==", var("a"), 200), op("==", var("b"), 200)),
        "properties": [{"name": "ok", "kind": "invariant", "expr": op(">=", var("a"), 0)}],
    }
    timed_out = statemachine.run(huge, Limits(seconds=0.01))
    assert (timed_out["status"], timed_out["error"]["code"]) == ("UNKNOWN_OR_TIMEOUT", "TIMEOUT")
    capped = statemachine.run(TURNSTILE, Limits(seconds=10, memory_mb=8))
    assert capped["status"] == "UNKNOWN_OR_TIMEOUT"
    assert capped["error"]["code"] in ("MEMORY_LIMIT", "SOLVER_ERROR")


def random_model(rng):
    names = ["a", "b", "c"]
    variables = {"a": {"type": "bool"}, "b": {"type": "int", "min": 0, "max": 3}, "c": {"type": "enum", "values": ["x", "y"]}}
    tests = [var("a"), op("not", var("a")), op("<", var("b"), 2), op(">=", var("b"), 1), op("==", var("c"), "x"), op("!=", var("c"), "x")]
    values = {"a": [True, False, op("not", var("a"))], "b": [0, 1, op("ite", op("<", var("b"), 3), op("+", var("b"), 1), 0)], "c": ["x", "y", op("ite", var("a"), "x", "y")]}

    def test(depth=2):
        if depth == 0 or rng.random() < 0.4:
            return rng.choice(tests)
        return op(rng.choice(["and", "or", "=>"]), test(depth - 1), test(depth - 1))

    actions = [{"name": f"act{i}", "guard": test(1), "effect": {n: rng.choice(values[n]) for n in rng.sample(names, rng.randint(1, 2))}} for i in range(3)]
    return {"contract": "logos.model-v1", "name": "random", "variables": variables, "init": op("and", test(), test()), "actions": actions,
            "terminal": test(), "properties": [{"name": "p", "kind": "invariant", "expr": op("or", test(), test())}]}


@pytest.mark.tool("tlc")
@pytest.mark.parametrize("seed", range(24))
def test_tlc_agrees_on_random_models(seed):
    model = random_model(random.Random(seed))
    ours, theirs = statemachine.run(model), tla.run_lowered(model)
    if theirs["error"] and "never happen" in theirs["error"]["message"]:
        assert ours["statistics"]["never_enabled"] or "Terminated" in theirs["error"]["message"]
        assert ours["status"] == "VERIFIED_BOUNDED"
        return
    assert ours["status"] == theirs["status"]
    refuted = [{n for n, s in claims(r).items() if s == "REFUTED"} for r in (ours, theirs)]
    assert refuted[1] <= refuted[0] and bool(refuted[0]) == bool(refuted[1])  # TLC stops at the first
    if ours["counterexample"]:
        assert len(ours["counterexample"]["steps"]) == len(theirs["counterexample"]["steps"])
    elif ours["status"] == "VERIFIED_BOUNDED":
        assert ours["statistics"]["states_explored"] == theirs["statistics"]["states_explored"]
