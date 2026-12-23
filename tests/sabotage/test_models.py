"""Every model of this repository, and every way it is known to break. Together with models/ this is what the image
will have to run without a network (LOGOS-010)."""

import json

import pytest
from conftest import ROOT, claims, fixture

from logos import cli
from logos.runners import datalog, tla

MODELS = ROOT / "models"


def tlc(name, tmp_path, *changes):
    path = MODELS / f"{name}.tla"
    text = path.with_suffix(".cfg").read_text()
    for old, new in changes:
        assert old in text
        text = text.replace(old, new)
    cfg = tmp_path / path.with_suffix(".cfg").name
    cfg.write_text(text)
    return tla.run_tlc(path, cfg)


def actions(receipt):
    return [s["action"] for s in receipt["counterexample"]["steps"][1:]]


# LOGOS-004

@pytest.mark.tool("tlc")
@pytest.mark.parametrize(("name", "depth"), [("praxis/GenerationFencing", 15), ("metron/WapAtomicCommit", 17)])
def test_the_specifications_hold(name, depth, tmp_path):
    found = tlc(name, tmp_path)
    assert found["status"] == "VERIFIED_BOUNDED" and found["bounds"]["exhaustive"] and found["bounds"]["depth"] == depth
    assert claims(found)["deadlock_free"] == "VERIFIED_BOUNDED"


@pytest.mark.tool("tlc")
@pytest.mark.parametrize(("name", "change", "broken", "run"), [
    ("praxis/GenerationFencing", ("Fenced = TRUE", "Fenced = FALSE"), "NoZombieCommit", ["Place", "DeclareLost", "Place", "Deliver", "Commit"]),
    ("praxis/GenerationFencing", ("Reconciled = TRUE", "Reconciled = FALSE"), "EffectAtMostOnce",
     ["Place", "Deliver", "Commit", "BeginApply", "CallOutside", "Crash", "Reconcile", "BeginApply", "CallOutside"]),
    ("metron/WapAtomicCommit", ("Gated = TRUE", "Gated = FALSE"), "ReadersSeeAudited", ["Start", "Write", "Publish"]),
    ("metron/WapAtomicCommit", ("Counted = TRUE", "Counted = FALSE"), "RowsConserved", ["Start", "Write", "Complete", "Audit"])])
def test_a_missing_guard_shows(name, change, broken, run, tmp_path):
    found = tlc(name, tmp_path, change)
    assert (found["status"], found["counterexample"]["property"], actions(found)) == ("REFUTED", broken, run)
    assert found["counterexample"]["minimal"]


# LOGOS-002A

@pytest.mark.tool("souffle")
def test_a_rule_that_derives_nothing_does_not_look_clean(tmp_path):
    document = fixture("datalog_absence.json")
    document["rules"] = document["rules"].replace("no_drain(N) :- inflow(N, _), not has_drain(N), not intended(N).", "no_drain(N) :- inflow(N, _), intended(N).")
    found = datalog.run(document)
    assert (found["status"], found["error"]["code"], found["result"]["derived"]["no_drain"]) == ("REFUTED", "EMPTY_RELATION_REGRESSION", [])
    document["rules"] = document["rules"].replace("no_drain(N) :- inflow(N, _), intended(N).\n", "")  # not even the rule is left
    assert datalog.run(document)["status"] == "UNKNOWN_OR_TIMEOUT"
    (tmp_path / "check.json").write_text(json.dumps(document))
    assert cli.main(["check-datalog", str(tmp_path / "check.json")]) == 3
