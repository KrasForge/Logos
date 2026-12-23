import pytest
import z3
from conftest import ROOT, UPSTREAM, claims

from logos import toolchain
from logos.lower import Unsupported, cilium, jpql
from logos.runners import process, smt
from logos.runners.process import Limits

X = "(declare-const x Int)(declare-const violation Bool)"


def test_answers():
    assert smt.run("t", X + "(assert (= violation (= (* x x) 2)))(assert (< 0 x 100))")["status"] == "PROVEN_UNBOUNDED"
    found = smt.run("t", X + "(assert (= violation (= (* x x) 49)))(assert (> x 0))")
    assert (found["status"], found["counterexample"]["steps"][0]["state"]) == ("REFUTED", {"x": "7"})


def test_assumptions_that_exclude_everything_prove_nothing():
    found = smt.run("t", X + "(assert (and (> x 1) (< x 1)))(assert (= violation (= x 5)))")
    assert (found["status"], found["error"]["code"]) == ("UNKNOWN_OR_TIMEOUT", "VACUOUS_SPEC_ERROR")


def test_a_probe_has_to_be_possible():
    text = X + "(declare-const probe Bool)(assert (> x 0))(assert (= violation (< x 0)))(assert (= probe {}))"
    assert claims(smt.run("t", text.format("(> x 5)"))) == {"violation": "PROVEN_UNBOUNDED", "probe": "PROVEN_UNBOUNDED"}
    assert claims(smt.run("t", text.format("(< x -5)"))) == {"violation": "PROVEN_UNBOUNDED", "probe": "REFUTED"}


@pytest.mark.parametrize("text", ['(include "/etc/passwd")', '(set-option :regular-output-channel "/tmp/x")', "(check-sat)", "(assert true", "assert", "(eval 1)", "(assert true)", X + "(assert (= violation y))", ")("])
def test_only_declarations_are_read(text):
    assert smt.run("t", text)["error"]["code"] == "INVALID_DOCUMENT"


def test_comments_and_strings_hide_nothing():
    assert smt.commands('; (exit)\n(assert (= "(exit)" "a""b"))(declare-const |(exit| Int)') == ["assert", "declare-const"]


def test_time_and_memory_run_out():
    hard = X + "(declare-const y Int)(declare-const z Int)(assert (and (> x 2) (> y 2) (> z 2)))(assert (= violation (= (+ (* x x x) (* y y y)) (* z z z))))"
    found = smt.run("t", hard, Limits(seconds=3))
    assert (found["status"], found["error"]["code"]) == ("UNKNOWN_OR_TIMEOUT", "TIMEOUT")


@pytest.mark.skipif(process.sandbox() != "bwrap", reason="there is no sandbox here")
def test_the_sandbox(tmp_path):
    secret = tmp_path / "secret"
    secret.write_text("s")
    work = tmp_path / "work"
    work.mkdir()

    def ok(*command):
        return process.run(command, work, Limits(seconds=10)).returncode == 0

    assert ok("true") and ok("touch", work / "here")
    assert not ok("cat", secret)
    assert not ok("touch", "/usr/x")
    assert not ok("bash", "-c", "exec 3<>/dev/tcp/127.0.0.1/22 || exit 1")
    assert process.run(["env"], work, Limits()).stdout.count("LOGOS_") == 0


# The translators

def holds(term):
    solver = z3.Solver()
    solver.add(term)
    return solver.check() == z3.sat


def policy(**rule):
    return [{"metadata": {"namespace": "a"}, "spec": {"endpointSelector": {}, "enableDefaultDeny": {"ingress": True}, "ingress": [rule]}}]


@pytest.mark.parametrize(("rule", "address", "open_"), [
    ({"fromCIDR": ["10.1.0.0/16"]}, "10.1.2.3", True), ({"fromCIDR": ["10.1.0.0/16"]}, "10.2.2.3", False), ({"fromCIDR": ["8.8.8.8/32"]}, "8.8.8.8", True),
    ({"fromCIDR": ["0.0.0.0/0"]}, "9.9.9.9", True), ({"fromCIDRSet": [{"cidr": "10.0.0.0/8", "except": ["10.1.0.0/16"]}]}, "10.1.0.1", False),
    ({"fromCIDRSet": [{"cidr": "10.0.0.0/8", "except": ["10.1.0.0/16"]}]}, "10.3.0.1", True), ({"fromEntities": ["cluster"]}, "10.3.0.1", False)])
def test_address_ranges(rule, address, open_):
    import ipaddress

    flow = cilium.Flow()
    here = z3.And(flow.wellformed, cilium.reachable(policy(**rule), flow), z3.Not(flow.source.is_pod), flow.source.entity == "world",
                  flow.source.address == int(ipaddress.ip_address(address)), flow.destination.is_pod, flow.destination.namespace == "a")
    assert holds(here) == open_


@pytest.mark.parametrize("rule", [{"fromCIDR": ["::/0"]}, {"fromGroups": []}, {"fromEntities": ["ingress"]}, {"fromEndpoints": [{"matchExpressions": []}]}, {"fromCIDRSet": [{"cidrGroupRef": "x"}]}])
def test_what_has_no_model_is_an_error(rule):
    with pytest.raises(Unsupported):
        cilium.reachable(policy(**rule), cilium.Flow())


@pytest.mark.parametrize(("where", "leaks"), [
    ("n.u = :t", False), ("n.u = :t AND n.a = 1", False), ("n.u = :t OR n.a = 1", True), ("n.a = 1 AND n.u = :t OR n.b = 2", True), ("n.u = :t AND (n.a = 1 OR n.b = 2)", False),
    ("NOT n.u = :t", True), ("n.d BETWEEN :x AND :y AND n.u = :t", False), ("n.u = :x AND :x = :t", False), ("n.u <> :t", True), ("(n.u = :t) ORDER BY n.u", False),
    ("LOWER(n.a) LIKE '% OR n.u' AND n.u = :t", False), ("n.u IN (:t)", True)])
def test_query_conditions(where, leaks):
    row = jpql.Row("r")
    found = row.formula(jpql.condition(f"SELECT n FROM N n WHERE {where}"))
    assert holds(z3.And(found, row.value("n.u") != row.value(":t"))) == leaks


def test_query_without_or_with_too_many_conditions():
    assert jpql.condition("SELECT n FROM N n") == []
    with pytest.raises(Unsupported):
        jpql.condition("SELECT n FROM N n WHERE n.a IN (SELECT m FROM M m WHERE m.u = :t)")


def test_a_model_finds_its_solver_wherever_the_toolchain_is(tmp_path, monkeypatch):
    """The edge model runs OPA from inside the child process; the image has the toolchain in /opt."""
    monkeypatch.setenv("LOGOS_TOOLCHAIN", str(toolchain.home()))
    monkeypatch.setenv("HOME", str(tmp_path))
    monkeypatch.delenv("XDG_DATA_HOME", raising=False)
    assert smt.run_model(ROOT / "models/oikos/edge.py", UPSTREAM / "Oikos")["status"] == "VERIFIED_BOUNDED"
