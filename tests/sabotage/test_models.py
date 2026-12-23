"""Every model of this repository, and every way it is known to break. Together with models/ this is what the image
will have to run without a network (LOGOS-010)."""

import json

import pytest
from conftest import fixture

from logos import cli
from logos.runners import datalog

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
