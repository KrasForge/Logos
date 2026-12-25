import json

import pytest
from conftest import ROOT

from logos import catalog, cli
from logos.contracts import LogosError
from logos.runners.process import Limits


@pytest.mark.parametrize(("options", "usual", "long"), [
    ([], None, None),
    (["--memory-mb", "512"], Limits(60, 512), Limits(300, 512)),
    (["--timeout", "7"], Limits(7, 4096), Limits(7, 4096)),
    (["--timeout", "7", "--memory-mb", "512"], Limits(7, 512), Limits(7, 512))])
def test_a_memory_limit_counts_without_a_time_limit(options, usual, long, tmp_path, monkeypatch):
    """Each option changes only what it names; without any, the engine's own limits stay."""
    seen = {}

    def runner(name):
        def run(*_, limits=None, **__):
            seen[name] = limits
            raise LogosError("SEEN", name)
        return run

    for module, name in ((catalog.tla, "run_tlc"), (catalog.tla, "run_apalache"), (catalog.lean, "run_file"), (catalog.smt, "run_file"), (catalog.smt, "run_model"),
                         (catalog.datalog, "run"), (catalog.optimize, "run"), (catalog.statemachine, "run")):
        monkeypatch.setattr(module, name, runner(f"{module.__name__.split('.')[-1]}.{name}"))
    for file, text in (("a.tla", ""), ("a.lean", ""), ("a.smt2", ""), ("a.py", 'UPSTREAM = "Up"\n'), ("a.json", '{"contract": "logos.datalog-check-v1"}'),
                       ("b.json", '{"contract": "logos.opt-problem-v1"}'), ("c.json", '{"contract": "logos.model-v1"}')):
        (tmp_path / file).write_text(text)
        assert cli.main(["check", str(tmp_path / file), "--upstream", f"Up={tmp_path}", *options]) == 3
    assert cli.main(["check", str(tmp_path / "a.tla"), "--backend", "apalache", *options]) == 3
    assert seen == {"tla.run_tlc": usual, "smt.run_file": usual, "datalog.run": usual, "optimize.run": usual, "statemachine.run": usual,
                    "tla.run_apalache": long, "lean.run_file": long, "smt.run_model": long}


def test_a_model_is_checked_by_logos_unless_told_otherwise(tmp_path, capsys):
    """TLC refuses `reachable`, so it cannot be what a model gets by default."""
    model = json.loads((ROOT / "tests/fixtures/model_turnstile.json").read_text())
    model["properties"].append({"name": "somewhere", "kind": "reachable", "expr": True})
    (tmp_path / "model.json").write_text(json.dumps(model))
    assert cli.main(["check", str(tmp_path / "model.json"), "--json"]) == 0
    found = json.loads(capsys.readouterr().out)
    assert found["backend"]["name"] == "logos-statemachine" and "somewhere" in {c["name"] for c in found["claims"]}
    assert cli.main(["check", str(tmp_path / "model.json"), "--backend", "tlc"]) == 3


@pytest.mark.tool("tlc")
def test_a_specification_is_still_checked_by_tlc(capsys):
    assert cli.main(["check", str(ROOT / "models/metron/WapAtomicCommit.tla"), "--json"]) == 0
    assert json.loads(capsys.readouterr().out)["backend"]["name"] == "tlc"
