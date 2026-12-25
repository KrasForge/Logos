import copy
import random
import sys

import pytest
from conftest import claims, fixture

from logos.runners import datalog, process
from logos.runners.datalog import Parser, Program, solve
from logos.runners.process import Limits

pytestmark = pytest.mark.tool("souffle")
REACH, ABSENCE = fixture("datalog_reachability.json"), fixture("datalog_absence.json")


def model(rules, **facts):
    return solve(Program.read(rules, facts))


@pytest.mark.parametrize("document", [REACH, ABSENCE], ids=lambda d: d["name"])
def test_both_engines_give_the_golden_result(document):
    found = datalog.run(document)
    assert claims(found) == {"matches_golden": "VERIFIED_BOUNDED", "souffle_agrees": "VERIFIED_BOUNDED"}


def test_absence_says_why():
    defects = datalog.run(ABSENCE)["result"]["missing_mechanisms"]
    assert [(d["kind"], d["subject"], d["because"]) for d in defects] == [
        ("permanent-lock", "locked", ['sets("enter", "locked")']), ("stuck-value", "fees", ['inflow("fees", "credit")'])]


def test_other_engines_are_compared():
    good = {**REACH, "observed": {"theirs": REACH["expected"]}}
    assert claims(datalog.run(good))["theirs_agrees"] == "VERIFIED_BOUNDED"
    bad = {**REACH, "observed": {"theirs": {"reach": REACH["expected"]["reach"][1:]}}}
    found = datalog.run(bad)
    assert (found["status"], found["counterexample"]["steps"][0]["state"]["missing"]) == ("REFUTED", [["a", "b"]])


def test_an_expectation_of_nothing_is_vacuous():
    assert datalog.run({**REACH, "expected": {"reach": []}})["error"]["code"] == "VACUOUS_SPEC_ERROR"


def test_values():
    found = model('p(X) :- n(X), ge(X, 2), ne(X, 3). s(X) :- n(X), eq(X, "é\\"\\n"). q(X, Y) :- n(X), n(Y), lt(X, Y).', n=[[1], [2], [3], [2.5], ['é"\n']])
    assert found.relations["p"] == {(2,), (2.5,)}
    assert found.relations["s"] == {('é"\n',)}
    assert len(found.relations["q"]) == 6  # a string is not compared with numbers


@pytest.mark.parametrize(("rules", "why"), [
    ("p(X) :- not q(X).", "not bound"), ("p(X) :- q(Y).", "not bound"), ("p(X) :- q(X), lt(X, Y).", "not bound"), ("p(X).", "variable"),
    ("p(X) :- q(X), not p(X).", "cycle"), ("lt(X, X) :- q(X).", "reserved"), ("p(X) :- q(X), q(X, X).", "arguments"), ("p(X) :- q(X)", "the end"),
    ("p(X) :- q(X), lt(X).", "two values"), ("p(X) :- q(X) & r(X).", "unexpected character"), ("p(", "the end")])
def test_wrong_rules_are_refused(rules, why):
    found = datalog.run({**REACH, "rules": rules, "facts": {"q": [["a"]]}, "outputs": ["p"], "expected": {"p": [["a"]]}})
    assert found["status"] == "UNKNOWN_OR_TIMEOUT"
    assert why in found["error"]["message"]


def random_program(rng):
    """Stratified by construction: a rule uses its own layer positively and lower ones as it likes."""
    names, rules = ["e0", "e1"], []
    for layer in range(3):
        head = f"p{layer}"
        for _ in range(rng.randint(1, 3)):
            body = [f"{rng.choice([*names, head])}({x}, {y})" for x, y in [("X", "Y"), ("Y", "Z")][: rng.randint(1, 2)]]
            bound = "XYZ"[: len(body) + 1]
            if rng.random() < 0.5:
                body.append(f"not {rng.choice(names)}({rng.choice(bound)}, {rng.choice(bound)})")
            if rng.random() < 0.4:
                body.append(f"{rng.choice(['lt', 'le', 'gt', 'ge', 'eq', 'ne'])}({rng.choice(bound)}, {rng.choice([*bound, '2', chr(34) + 'b' + chr(34)])})")
            rules.append(f"{head}({rng.choice(bound)}, {rng.choice(bound)}) :- {', '.join(body)}.")
        names.append(head)
    values = [1, 2, 3, "a", "b"]
    facts = {n: [[rng.choice(values), rng.choice(values)] for _ in range(rng.randint(1, 6))] for n in ("e0", "e1")}
    return "\n".join(rules), facts, ["p0", "p1", "p2"]


@pytest.mark.parametrize("seed", range(40))
def test_random_programs_agree_with_souffle(seed):
    rules, facts, outputs = random_program(random.Random(seed))
    program = Program.read(rules, facts)
    ours = solve(program).relations
    assert datalog.souffle(program, outputs, datalog.Limits()) == {n: ours[n] for n in outputs}


@pytest.mark.integration
def test_agrees_with_audit_core(checkout):
    sys.path.insert(0, str(checkout("audit-core") / "src"))
    from audit_core.logic.datalog import solve as theirs

    for seed in range(400):
        rules, facts, outputs = random_program(random.Random(seed))
        ours, reference = solve(Program.read(rules, facts)), theirs(rules, facts={k: [tuple(r) for r in v] for k, v in facts.items()})
        assert {n: ours.rows(n) for n in outputs} == {n: reference.query(n) for n in outputs}, rules


def test_evaluation_does_not_depend_on_the_order_of_the_facts():
    turned = copy.deepcopy(ABSENCE)
    turned["facts"] = {k: v[::-1] for k, v in reversed(ABSENCE["facts"].items())}
    assert datalog.run(turned)["result"] == datalog.run(ABSENCE)["result"]


def test_the_parser_reads_comments_and_constants():
    facts, rules = Parser('% one\nf(a, "b", -1, 2.5). // two\np(X) :- q(_, X), q(X, _).').program()
    assert facts[0].args == ("a", "b", -1, 2.5)
    assert len({v for literal in rules[0].body for v in literal.atom.variables()}) == 3  # each _ is a variable of its own


def test_python_datalog_runs_sandboxed_with_timeout_and_memory_limits():
    found = datalog.run(REACH)
    assert found["backend"]["sandbox"] == process.sandbox() and found["backend"]["sandbox"] != "in-process"
    timed_out = datalog.run(REACH, Limits(seconds=0.001))
    assert (timed_out["status"], timed_out["error"]["code"]) == ("UNKNOWN_OR_TIMEOUT", "TIMEOUT")
    capped = datalog.run(REACH, Limits(seconds=10, memory_mb=8))
    assert capped["status"] == "UNKNOWN_OR_TIMEOUT"
    assert capped["error"]["code"] in ("MEMORY_LIMIT", "SOLVER_ERROR")
