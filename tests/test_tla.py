import pytest
from conftest import ROOT, claims, fixture

from logos.contracts import LogosError
from logos.runners import tla, tlavalue
from logos.runners.process import Limits

pytestmark = pytest.mark.tool("tlc", "apalache")


@pytest.fixture
def spec(tmp_path):
    def make(body, cfg="INIT Init\nNEXT Next\nINVARIANT Small\n"):
        (tmp_path / "S.tla").write_text(f"---- MODULE S ----\nEXTENDS Integers\nVARIABLE\n  \\* @type: Int;\n  x\n{body}\n====\n")
        (tmp_path / "S.cfg").write_text(cfg)
        return tmp_path / "S.tla"
    return make


COUNT = "Init == x = 0\nNext == x' = (x + 1) % 4\nSmall == x < 4"


def test_values():
    assert tlavalue.parse('[a |-> <<1, -2>>, b |-> {"x", TRUE}, c |-> (1 :> "p" @@ 2 :> {}), d |-> 1..3, e |-> m1]') == {
        "a": [1, -2], "b": {"set": ["x", True]}, "c": {"1": "p", "2": {"set": []}}, "d": {"set": [1, 2, 3]}, "e": "m1"}
    for wrong in ("[a |-> ]", "<<1", "1 2", "$"):
        with pytest.raises(LogosError):
            tlavalue.parse(wrong)


def test_configuration():
    cfg = "CONSTANTS\n  A = 1\n  Nodes = {\"n1\", \"n2\"}\n  Flag = TRUE\n  Op <- Impl\nSYMMETRY Perms\nINVARIANTS\n  P\n  Q \\* why\n(* block\ncomment *)\nPROPERTY R\nCHECK_DEADLOCK FALSE"
    assert tla.configuration(cfg) == (["P", "Q"], ["R"])
    assert tla.cfg_bounds(cfg) == {
        "constants": {"A": 1, "Nodes": {"set": ["n1", "n2"]}, "Flag": True, "Op": "Impl"},
        "symmetry": ["Perms"],
    }


def test_both_checkers_say_how_far_they_looked(spec):
    path = spec(COUNT)
    full, partial = tla.run_tlc(path), tla.run_apalache(path, length=5)
    assert (full["status"], full["bounds"]) == (
        "VERIFIED_BOUNDED",
        {"depth": 4, "states": 4, "exhaustive": True, "instance": "S.cfg", "constants": {}, "symmetry": []},
    )
    assert (partial["status"], partial["bounds"]["depth"], partial["bounds"]["exhaustive"]) == ("VERIFIED_BOUNDED", 5, False)
    assert partial["bounds"]["constants"] == {} and partial["bounds"]["symmetry"] == []


def test_tlc_records_parsed_constants_and_symmetry_sets(tmp_path):
    (tmp_path / "Sym.tla").write_text(
        "---- MODULE Sym ----\nEXTENDS TLC, FiniteSets, Integers\nCONSTANTS Nodes, Limit\n"
        "VARIABLES x, step\nSym == Permutations(Nodes)\n"
        "Init == x \\in Nodes /\\ step = 0\n"
        "Next == x' \\in Nodes /\\ step' = (step + 1) % Limit\n"
        "Valid == x \\in Nodes /\\ Cardinality(Nodes) <= Limit /\\ step < Limit\n====\n"
    )
    (tmp_path / "Sym.cfg").write_text(
        "CONSTANTS\n  Nodes = {n1, n2}\n  Limit = 2\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Valid\n"
    )
    found = tla.run_tlc(tmp_path / "Sym.tla")
    assert found["status"] == "VERIFIED_BOUNDED", found
    assert found["bounds"]["constants"] == {"Nodes": {"set": ["n1", "n2"]}, "Limit": 2}
    assert found["bounds"]["symmetry"] == ["Sym"]


def test_both_checkers_find_the_same_run(spec):
    path = spec("Init == x = 0\nNext == x' = x + 1\nSmall == x < 3")
    runs = [r["counterexample"] for r in (tla.run_tlc(path), tla.run_apalache(path))]
    assert [[s["state"] for s in r["steps"]] for r in runs] == [[{"x": n} for n in range(4)]] * 2


@pytest.mark.parametrize("run", [tla.run_tlc, tla.run_apalache])
def test_a_specification_without_states_does_not_pass(spec, run):
    found = run(spec("Init == x = 0 /\\ FALSE\nNext == x' = x\nSmall == x < 4"))
    assert (found["status"], found["error"]["code"]) == ("UNKNOWN_OR_TIMEOUT", "VACUOUS_SPEC_ERROR")


@pytest.mark.parametrize("run", [tla.run_tlc, tla.run_apalache])
def test_a_deadlock_does_not_pass(spec, run):
    found = run(spec("Init == x = 0\nNext == x < 2 /\\ x' = x + 1\nSmall == x < 4"))
    assert (found["status"], found["error"]["code"]) == ("REFUTED", "VACUOUS_SPEC_ERROR")
    assert found["counterexample"]["steps"][-1]["state"] == {"x": 2}


def test_an_action_that_never_happens_does_not_pass(spec):
    found = tla.run_tlc(spec("Init == x = 0\nStay == x' = x\nJump == x > 9 /\\ x' = 0\nNext == Stay \\/ Jump\nSmall == x < 4"))
    assert found["error"]["code"] == "VACUOUS_SPEC_ERROR" and "Jump" in found["error"]["message"]


@pytest.mark.parametrize("run", [tla.run_tlc, tla.run_apalache])
def test_the_first_state_can_be_the_counterexample(spec, run):
    found = run(spec("Init == x = 9\nNext == x' = x\nSmall == x < 4"))
    assert (found["status"], [s["state"] for s in found["counterexample"]["steps"]]) == ("REFUTED", [{"x": 9}])


def test_liveness(spec):
    path = spec("Init == x = 0\nNext == x' = (x + 1) % 4\nSmall == x < 4\nThree == <>(x = 3)", "INIT Init\nNEXT Next\nPROPERTY Three\n")
    found = tla.run_tlc(path)
    assert (found["status"], found["counterexample"]["kind"], found["counterexample"]["minimal"]) == ("REFUTED", "liveness", False)
    assert found["counterexample"]["loop_to"] is not None


def test_mistakes_and_time(spec):
    assert tla.run_tlc(spec("Init == y = 0\nNext == x' = x"))["error"]["code"] == "SOLVER_ERROR"
    assert tla.run_tlc(spec(COUNT), limits=Limits(seconds=0.05))["error"]["code"] == "TIMEOUT"
    with pytest.raises(LogosError, match="there is no"):
        tla.run_tlc(ROOT / "nothing.tla")


def test_a_lowered_model_speaks_of_the_model():
    model = fixture("model_turnstile.json")
    model["properties"][0]["expr"] = {"op": "<", "args": [{"var": "coins"}, 1]}
    found = tla.run_lowered(model)
    assert [s["action"] for s in found["counterexample"]["steps"]] == [None, "coin"]
    assert (found["counterexample"]["property"], claims(found)) == ("paid", {"paid": "REFUTED"})
