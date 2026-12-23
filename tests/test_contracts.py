import ast
import copy
import json
import subprocess
import sys
import tomllib

import jsonschema
import pytest
from conftest import ROOT, claims

from logos import catalog, cli, contracts, drift, receipt, toolchain
from logos.contracts import LogosError

ZERO = "sha256:" + "0" * 64


def issue(**found):
    outcome = receipt.Outcome(**{"status": receipt.PROVEN, "claims": [receipt.claim("p", receipt.PROVEN)], **found})
    return receipt.issue(receipt.Subject("x", "smt", "text"), receipt.Backend("z3", "1"), lambda: outcome)


def test_the_schemas_are_valid_and_generated():
    before = {p.name: p.read_text() for p in (ROOT / "schemas").glob("*.json")}
    assert {n.removesuffix(".json") for n in before} == set(contracts.ALL)
    for text in before.values():
        jsonschema.Draft202012Validator.check_schema(json.loads(text))
    sys.path.insert(0, str(ROOT / "scripts"))
    import gen_schemas

    assert {f"{n}.json": json.dumps(b, indent=2) + "\n" for n, b in gen_schemas.SCHEMAS.items()} == before


def test_a_receipt_cannot_claim_more_than_it_shows():
    assert issue()["status"] == receipt.PROVEN
    for wrong in ({"status": receipt.REFUTED}, {"status": receipt.BOUNDED}, {"bounds": {"depth": 3}}, {"claims": []}, {"status": receipt.UNKNOWN},
                  {"error": ("X", "y")}, {"status": receipt.BOUNDED, "bounds": {}}):
        with pytest.raises(LogosError, match="not a logos.receipt-v1"):
            issue(**wrong)


def test_a_changed_receipt_is_noticed():
    found = issue()
    assert receipt.genuine(found)
    assert not receipt.genuine({**found, "status": receipt.BOUNDED})


def test_a_check_that_breaks_off_is_unknown():
    def fail():
        raise LogosError("TIMEOUT", "too slow")
    found = receipt.issue(receipt.Subject("x", "smt", ""), receipt.Backend("z3", "1"), fail)
    assert (found["status"], found["error"]["code"]) == (receipt.UNKNOWN, "TIMEOUT")


def test_logos_knows_no_client():
    """LOGOS-INV-04: no compiler of a chain, and no import from an application."""
    foreign = {"audit_core", "praxis", "metron", "modulo", "oikos", "laplace", "techne", "noesis", "web3", "eth_abi", "solcx", "vyper", "slither"}
    for path in [*(ROOT / "src").rglob("*.py"), *(ROOT / "models").rglob("*.py")]:
        for node in ast.walk(ast.parse(path.read_text())):
            names = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module or ""] if isinstance(node, ast.ImportFrom) else []
            assert not {n.split(".")[0] for n in names} & foreign, path
    for path in (ROOT / "src").rglob("*.py"):
        assert not {"solc", "forge", "snarkjs"} & {n.value for n in ast.walk(ast.parse(path.read_text())) if isinstance(n, ast.Constant) and isinstance(n.value, str)}, path


def test_the_pins_agree():
    environment = tomllib.loads((ROOT / ".mise.toml").read_text())["env"]
    dependencies = " ".join(tomllib.loads((ROOT / "pyproject.toml").read_text())["project"]["dependencies"])
    for name, pin in toolchain.lock().items():
        assert environment[f"LOGOS_{name.upper()}_VERSION"] == pin["version"], name
        assert "python" not in pin or pin["python"] in dependencies, name
        assert "url" not in pin or len(pin["sha256"]) == 64, name


# LOGOS-001: a changed byte upstream makes the receipt stale, and the exit code is 2.

@pytest.fixture
def bound(tmp_path):
    (tmp_path / "up").mkdir()
    (tmp_path / "models").mkdir()
    (tmp_path / "up/contract.schema.json").write_text('{"type": "object"}')
    proof = tmp_path / "models/P.smt2"
    proof.write_text("(declare-const violation Bool)(declare-const x Int)(assert (= violation (and (< x 0) (> x 0))))")
    result = catalog.check_file(proof)
    assert result["status"] == receipt.PROVEN
    (tmp_path / "receipt.json").write_text(json.dumps(result))
    (tmp_path / "bindings.json").write_text(json.dumps({"contract": contracts.BINDING, "bindings": [{
        "id": "P", "proof": {"models/P.smt2": contracts.file_digest(proof)},
        "upstream": [{"repo": "Up", "commit": "0" * 40, "files": {"contract.schema.json": contracts.file_digest(tmp_path / "up/contract.schema.json")}}]}]}))
    return tmp_path


def run_drift(path, *more, upstream=True):
    return cli.main(["drift", "--bindings", str(path / "bindings.json"), "--root", str(path), "--receipt", str(path / "receipt.json"),
                     *(["--upstream", f"Up={path / 'up'}"] if upstream else []), *more])


def test_drift(bound, capsys):
    assert run_drift(bound) == 0
    assert "FRESH  receipt" in capsys.readouterr().out
    schema = bound / "up/contract.schema.json"
    data = bytearray(schema.read_bytes())
    data[1] ^= 1
    schema.write_bytes(data)
    assert run_drift(bound) == 2
    out = capsys.readouterr().out
    assert "STALE  receipt" in out and "Up:contract.schema.json" in out


def test_drift_when_the_file_or_the_checkout_is_gone(bound):
    assert run_drift(bound, upstream=False) == 3  # nobody has looked, so it is not fresh
    (bound / "up/contract.schema.json").unlink()
    assert run_drift(bound) == 2


def test_drift_of_the_proof_and_of_the_receipt(bound):
    changed = json.loads((bound / "receipt.json").read_text())
    changed["claims"][0]["name"] = "something else"
    (bound / "receipt.json").write_text(json.dumps(changed))
    assert run_drift(bound) == 2
    (bound / "models/P.smt2").write_text("; nothing")
    assert run_drift(bound) == 2


def test_the_command_exits_with_2(bound):
    (bound / "up/contract.schema.json").write_text("{}")
    done = subprocess.run([sys.executable, "-m", "logos.cli", "drift", "--bindings", bound / "bindings.json", "--root", bound, "--upstream", f"Up={bound / 'up'}"], capture_output=True)
    assert done.returncode == 2


def test_an_unknown_proof_is_unchecked(bound):
    found = drift.report(json.loads((bound / "bindings.json").read_text()), bound, drift.checkouts({"Up": bound / "up"}), [issue()])
    assert found["receipts"][0]["freshness"] == drift.UNCHECKED


def test_the_bindings_of_this_repository_are_in_step():
    found = drift.report(catalog.bindings(), ROOT, drift.checkouts({}))
    assert {b["id"]: b["changed"] for b in found["bindings"]} == {b["id"]: [] for b in found["bindings"]}
    snapshots = drift.report(catalog.bindings(), ROOT, drift.checkouts({n: ROOT / "tests/fixtures/upstream" / n for n in ("Oikos", "Modulo")}))
    assert {b["id"] for b in snapshots["bindings"] if b["freshness"] == drift.FRESH} == {"dark_mesh", "edge", "tenant_scoping"}


def test_promotion_needs_a_fresh_and_a_passing_proof(bound):
    (bound / "models/bindings.json").write_text((bound / "bindings.json").read_text())
    known = catalog.Catalog(bound)
    good = drift.checkouts({"Up": bound / "up"})
    assert known.freshness(good)["promotable"]
    assert not known.freshness(drift.checkouts({}))["promotable"]
    assert not known.freshness(good, run=False)["promotable"]
    assert not known.freshness(drift.observed({"Up": {"contract.schema.json": ZERO}}))["promotable"]
    with pytest.raises(LogosError, match="there is no proof"):
        known.freshness(good, ["Other"])
    # The proof no longer holds, however fresh it is.
    text = "(declare-const violation Bool)(assert violation)"
    (bound / "models/P.smt2").write_text(text)
    document = json.loads((bound / "bindings.json").read_text())
    document["bindings"][0]["proof"]["models/P.smt2"] = contracts.digest(text.encode())
    (bound / "models/bindings.json").write_text(json.dumps(document))
    found = catalog.Catalog(bound).freshness(good)
    assert (found["freshness"], found["proofs"][0]["status"], found["promotable"]) == ("FRESH", "REFUTED", False)


def test_a_stored_receipt_counts_only_for_the_same_proof(bound, tmp_path):
    (bound / "models/bindings.json").write_text((bound / "bindings.json").read_text())
    stored = tmp_path / "stored"
    stored.mkdir()
    original = json.loads((bound / "receipt.json").read_text())
    (stored / "P.json").write_text(json.dumps(original))
    assert catalog.Catalog(bound, stored=stored).receipt("P") == original
    forged = copy.deepcopy(original)
    forged["duration_ms"] = 1_000_000
    (stored / "P.json").write_text(json.dumps(forged))
    assert catalog.Catalog(bound, stored=stored).receipt("P")["duration_ms"] != 1_000_000
    assert claims(original) == {"violation": receipt.PROVEN}
