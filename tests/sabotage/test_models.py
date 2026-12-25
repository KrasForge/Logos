"""Every model of this repository, and every way it is known to break. Together with models/ this is what the image
has to run without a network (LOGOS-010)."""

import json
import subprocess

import pytest
from conftest import ROOT, UPSTREAM, claims, fixture

from logos import cli
from logos.runners import datalog, lean, smt, tla

MODELS = ROOT / "models"
JAVA = "backend/src/main/java/com/modulo/"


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
@pytest.mark.parametrize(("name", "depth"), [("praxis/GenerationFencing", 18), ("metron/WapAtomicCommit", 17)])
def test_the_specifications_hold(name, depth, tmp_path):
    found = tlc(name, tmp_path)
    assert found["status"] == "VERIFIED_BOUNDED" and found["bounds"]["exhaustive"] and found["bounds"]["depth"] == depth
    assert claims(found)["deadlock_free"] == "VERIFIED_BOUNDED"


@pytest.mark.tool("tlc")
@pytest.mark.parametrize(("name", "change", "broken", "run"), [
    ("praxis/GenerationFencing", ("Fenced = TRUE", "Fenced = FALSE"), "NoZombieCommit", ["Place", "DeclareLost", "Place", "Deliver", "Commit"]),
    ("praxis/GenerationFencing", ("  Reconciled = TRUE", "  Reconciled = FALSE"), "EffectAtMostOnce",
     ["Place", "Deliver", "Commit", "BeginApply", "CallOutside", "Crash", "Reconcile", "BeginApply", "CallOutside"]),
    ("praxis/GenerationFencing", ("UndoReconciled = TRUE", "UndoReconciled = FALSE"), "AppliedMeansSeen",
     ["Place", "Deliver", "Commit", "BeginApply", "CallOutside", "RecordReceipt", "BeginUndo", "UndoOutside", "CrashUndo", "ReconcileUndo"]),
    ("metron/WapAtomicCommit", ("Gated = TRUE", "Gated = FALSE"), "ReadersSeeAudited", ["Start", "Write", "Publish"]),
    ("metron/WapAtomicCommit", ("Counted = TRUE", "Counted = FALSE"), "RowsConserved", ["Start", "Write", "Complete", "Audit"])])
def test_a_missing_guard_shows(name, change, broken, run, tmp_path):
    found = tlc(name, tmp_path, change)
    assert (found["status"], found["counterexample"]["property"], actions(found)) == ("REFUTED", broken, run)
    assert found["counterexample"]["minimal"]


# LOGOS-006

@pytest.mark.tool("tlc")
def test_laplace_keeps_the_checkpoint(tmp_path):
    found = tlc("laplace/SuperblockRecovery", tmp_path)
    assert found["status"] == "VERIFIED_BOUNDED" and found["bounds"]["exhaustive"]


@pytest.mark.tool("tlc")
@pytest.mark.parametrize(("change", "broken", "end"), [
    (("Barrier = TRUE", "Barrier = FALSE"), "CheckpointSurvives", ["WriteSuper", "Evict", "PowerCut"]),
    (("TwoCopies = TRUE", "TwoCopies = FALSE"), "CheckpointSurvives", ["FlushSlot", "WriteSuper", "PowerCut"]),  # cut in the middle of the only copy
    (("ClearCommits = TRUE", "ClearCommits = FALSE"), "NeverOlder", ["Quiesce", "Clear", "PowerCut"])])  # the other copy names an older checkpoint
def test_laplace_needs_the_flush_both_copies_and_a_clear_that_commits(change, broken, end, tmp_path):
    found = tlc("laplace/SuperblockRecovery", tmp_path, change)
    assert (found["status"], found["counterexample"]["property"], actions(found)[-3:]) == ("REFUTED", broken, end)


@pytest.mark.tool("lean")
def test_the_delegation_lattice_is_proven():
    found = lean.run_file(MODELS / "praxis/ChildDelegation.lean")
    assert (found["status"], found["bounds"]) == ("PROVEN_UNBOUNDED", None)
    assert {f"Praxis.{n}" for n in ("le_meet", "delegation_never_widens", "descendant_permits_only_what_root_permits", "narrowing_exists")} <= claims(found).keys()


@pytest.mark.tool("lean")
def test_hash_chain_conservation_is_proven():
    found = lean.run_file(MODELS / "praxis/HashChainConservation.lean")
    assert (found["status"], found["bounds"]) == ("PROVEN_UNBOUNDED", None)
    assert {
        f"HashChain.{n}"
        for n in ("chainHead_injective", "tamper_changes_head", "ledger_conserves_balance", "same_head_conserves_history_and_balance", "nonempty_chain_witness")
    } <= claims(found).keys()


@pytest.mark.tool("lean")
def test_hash_chain_conservation_rejects_sorry(tmp_path):
    text = (MODELS / "praxis/HashChainConservation.lean").read_text()
    proof = "exact ⟨hhist, hbal⟩"
    assert proof in text
    (tmp_path / "HashChainConservation.lean").write_text(text.replace(proof, "sorry"))
    found = lean.run_file(tmp_path / "HashChainConservation.lean")
    assert (found["status"], found["error"]["code"]) == ("REFUTED", "UNPROVEN_AXIOM")
    assert "sorryAx" in str(found)


@pytest.mark.tool("lean")
def test_a_hidden_sorry_shows(tmp_path):
    text = (MODELS / "praxis/ChildDelegation.lean").read_text()
    proof = "fun c h => ⟨c, h, le_refl c⟩"
    assert proof in text
    (tmp_path / "Helper.lean").write_text("theorem helper (p : Prop) : p := by sorry")
    (tmp_path / "ChildDelegation.lean").write_text("import Helper\n" + text.replace(proof, "helper _"))
    found = lean.run_file(tmp_path / "ChildDelegation.lean")
    assert (found["status"], found["error"]["code"], found["counterexample"]["steps"][0]["state"]) == (
        "REFUTED", "UNPROVEN_AXIOM", {"constant": "Praxis.covered_refl", "axioms": ["sorryAx"]})
    assert "Praxis.delegation_never_widens: sorryAx" in found["claims"][0]["detail"]


# LOGOS-005

@pytest.mark.tool("opa")
@pytest.mark.parametrize(("model", "upstream", "status"), [("oikos/dark_mesh", "Oikos", "PROVEN_UNBOUNDED"), ("oikos/edge", "Oikos", "VERIFIED_BOUNDED"), ("modulo/tenant_scoping", "Modulo", "PROVEN_UNBOUNDED")])
def test_the_policies_hold(model, upstream, status):
    assert smt.run_model(MODELS / f"{model}.py", UPSTREAM / upstream)["status"] == status


CIDR = ("  ingress:\n", "  ingress:\n  - fromCIDR:\n    - 0.0.0.0/0\n")


@pytest.mark.parametrize("app", ["metron", "laplace"])
def test_a_wildcard_range_opens_the_mesh(app, edited):
    """OIKOS-025: the answer is a packet that gets through."""
    root = edited(UPSTREAM / "Oikos", {f"policies/cilium/{app}/policy.yaml": [CIDR]})
    found = smt.run_model(MODELS / "oikos/dark_mesh.py", root)
    packet = found["counterexample"]["steps"][0]["state"]
    assert found["status"] == claims(found)["a dark port is never reached from outside the cluster"] == "REFUTED"
    assert packet["source"]["entity"] == "world" and packet["source"]["address"].count(".") == 3
    assert packet["destination"] == {"namespace": app}
    assert packet["port"] == 1236 or 8100 <= packet["port"] <= 8350


@pytest.mark.parametrize(("file", "old", "new", "broken"), [
    ("apps/metron/metron.yaml", "METRON_TLS_CLIENT_CA_FILE", "METRON_UNUSED", "the dark ports of metron are reached only with mutual TLS"),
    ("apps/laplace/laplace.yaml", "        - --client-ca=/etc/laplace/ca/oikos-internal-ca.pem\n", "", "the dark ports of laplace are reached only with mutual TLS"),
    ("apps/morphe/morphe.yaml", "        - --tls-client-ca=/etc/morphe/ca/oikos-internal-ca.pem\n", "", "the dark ports of morphe are reached only with mutual TLS"),
    ("policies/cilium/morphe/policy.yaml", "  egress: []", "  egress:\n  - toEntities:\n    - cluster", "Morphe opens no connection, not even inside the cluster"),
    ("apps/chora/chora.yaml", "        - --tls-client-ca=/etc/chora/ca/oikos-internal-ca.pem\n", "", "the dark ports of chora are reached only with mutual TLS"),
    ("apps/logos/logos.yaml", "LOGOS_TLS_CLIENT_CA_FILE", "LOGOS_UNUSED", "the dark ports of logos are reached only with mutual TLS"),
    ("policies/cilium/logos/policy.yaml", "  egress: []", "  egress:\n  - toEntities:\n    - cluster", "Logos opens no connection, not even inside the cluster"),
    ("apps/audit-core/audit-core.yaml", "AUDIT_CORE_TLS_CLIENT_CA_FILE", "AUDIT_CORE_UNUSED", "the dark ports of audit-core are reached only with mutual TLS"),
    ("policies/cilium/audit-core/policy.yaml", "  egress: []", "  egress:\n  - toEntities:\n    - cluster", "Audit-core opens no connection, not even inside the cluster"),
    ("policies/cilium/garden/policy.yaml", "  egress: []", "  egress:\n  - toEntities:\n    - world", "Garden opens no connection, not even inside the cluster"),
    ("policies/cilium/garden/policy.yaml", "port: '8080'", "port: '8081'", "Garden answers on nothing but its one port"),
    ("policies/cilium/metron/policy.yaml", "ingress: true", "ingress: false", "a dark port is never reached from outside the cluster"),
    ("policies/cilium/metron/policy.yaml", "  ingress:\n", "  ingressDeny: []\n  ingress:\n", "the network policies can be modelled"),
    ("policies/cilium/metron/policy.yaml", "port: '8150'", "port: '8151'", "Techne reaches Metron over MCP"),
    ("policies/cilium/metron/policy.yaml", "  - toEntities:\n    - world\n", "  - toCIDR:\n    - 0.0.0.0/0\n  - toEntities:\n    - world\n", "no application opens a dark port outside the cluster")])
def test_other_holes_in_the_mesh(file, old, new, broken, edited):
    found = smt.run_model(MODELS / "oikos/dark_mesh.py", edited(UPSTREAM / "Oikos", {file: [(old, new)]}))
    assert claims(found).get(broken) == "REFUTED", claims(found)


def test_a_peer_that_is_not_listed(edited):
    root = edited(UPSTREAM / "Oikos", {
        "policies/cilium/laplace/policy.yaml": [("pod.namespace: tailscale", "pod.namespace: modulo")],
        "policies/cilium/modulo/policy.yaml": [("  egress:\n  - toEndpoints:\n", "  egress:\n  - toEndpoints:\n    - matchLabels:\n        k8s:io.kubernetes.pod.namespace: laplace\n  - toEndpoints:\n")]})
    found = smt.run_model(MODELS / "oikos/dark_mesh.py", root)
    assert claims(found)["the dark ports of laplace are reached only by praxis, tailscale, techne"] == "REFUTED"


POLICY = "policies/opa/modulo-edge/policy.rego"


@pytest.mark.tool("opa")
@pytest.mark.parametrize(("file", "old", "new", "broken"), [
    (POLICY, '"editor" in granted\n\tnot admin_route', '"editor" in granted', "administration needs the admin role"),
    (POLICY, "\tvalid\n", "", "no request passes without a genuine token, except to public routes"),
    (POLICY, "default allow := false", "default allow := true", "no request passes without a genuine token, except to public routes"),
    (POLICY, 'method in {"GET", "HEAD"}', 'method in {"GET", "HEAD", "POST"}', "viewers cannot write"),
    (POLICY, "claims.client_id == data.edge.release_gate", 'claims.client_id == "modulo-frontend"', "a genuine token passes only with a role in Modulo"),
    (POLICY, "claims.groups", "claims.groups\n\nroles contains role if some role in claims.realm_access.roles", "the edge policy can be modelled"),
    (POLICY, '"admin" in granted', '"nobody" in granted', "an admin can administer"),
    ("apps/modulo/modulo.yaml", "failOpen: false", "failOpen: true", "every way to Modulo's backend asks OPA")])
def test_holes_in_the_edge(file, old, new, broken, edited):
    found = smt.run_model(MODELS / "oikos/edge.py", edited(UPSTREAM / "Oikos", {file: [(old, new)]}))
    assert claims(found)[broken] == "REFUTED"


@pytest.mark.parametrize(("file", "old", "new", "method"), [
    ("link/NoteLinkRepository.java", "AND (nl.sourceNote = :note OR nl.targetNote = :note)", "AND nl.sourceNote = :note OR nl.targetNote = :note", "NoteLinkRepository.findBySourceNoteOrTargetNote"),
    ("link/NoteLinkRepository.java", "nl.sourceNote.userId = :#{tenant.ownerId} AND nl.targetNote.userId = :#{tenant.ownerId} AND (nl.linkType", "nl.sourceNote.userId = :#{tenant.ownerId} AND (nl.linkType", "NoteLinkRepository.findByLinkType"),
    ("tag/TagRepository.java", "t.id = :id AND t.userId = :#{tenant.ownerId}", "t.id = :id", "TagRepository.findById")])
def test_a_query_that_leaves_the_tenant(file, old, new, method, edited):
    found = smt.run_model(MODELS / "modulo/tenant_scoping.py", edited(UPSTREAM / "Modulo", {JAVA + file: [(old, new)]}))
    assert claims(found)[f"{method} keeps to the tenant"] == "REFUTED"
    assert sum(s == "REFUTED" for s in claims(found).values()) == 1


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


# LOGOS-008

@pytest.mark.tool("tlc")
@pytest.mark.integration
def test_laplace_survives_the_schedule_that_the_flush_is_for(tmp_path, checkout):
    """The schedule that loses a checkpoint without the flush, against Laplace's own code."""
    laplace = checkout("Laplace")
    model = tmp_path / "SuperblockRecovery.tla"
    model.write_text((MODELS / "laplace/SuperblockRecovery.tla").read_text())
    model.with_suffix(".cfg").write_text((MODELS / "laplace/SuperblockRecovery.cfg").read_text().replace("Barrier = TRUE", "Barrier = FALSE"))
    assert cli.main(["check", str(model), "--receipts", str(tmp_path)]) == 1
    transcript = tmp_path / "transcript.json"
    assert cli.main(["trace", str(tmp_path / "SuperblockRecovery.json"), "--to", "laplace", "--output", str(transcript)]) == 0

    def replay(*options):
        return subprocess.run(["python3", MODELS / "laplace/replay/replay.py", transcript, laplace, *options], capture_output=True, text=True)

    lost, kept = replay("--no-barrier"), replay()
    assert (lost.returncode, "epoch 1 was durable" in lost.stdout) == (1, True), lost
    assert (kept.returncode, "load returns 0, epoch 2" in kept.stdout) == (0, True), kept
    torn = json.loads(transcript.read_text())
    assert torn["schema"] == "laplace.fault-transcript-v1"
    evict = max(i for i, e in enumerate(torn["scenario"]["events"]) if e["op"] == "Evict")
    (sector,) = torn["scenario"]["events"].pop(evict)["changes"]["cache"]
    torn["scenario"]["events"][-1]["changes"]["disk"] = {sector: None}
    transcript.write_text(json.dumps(torn))
    halved = replay()  # the power goes in the middle of the superblock: the other copy still stands
    assert (halved.returncode, "load returns 0, epoch 1;" in halved.stdout) == (0, True), halved


@pytest.mark.integration
def test_laplace_clears_its_store_in_one_commit(tmp_path, checkout):
    """Two checkpoints, then a clear by Laplace's own code: a power cut leaves the second one or none, never the first."""
    laplace, transcript = checkout("Laplace"), tmp_path / "transcript.json"

    def event(op, sector=None):
        return {"op": op, "changes": {"cache": {sector: None}} if sector else {}}

    def checkpoint(slot, copy):
        return [event("Begin"), event("WriteData", f"data{slot}"), event("WriteHeader", f"header{slot}"), event("FlushSlot"), event("WriteSuper", copy)]

    def load(*events):
        events = [*checkpoint(0, "superA"), event("Quiesce"), *checkpoint(1, "superB"), event("Quiesce"), event("Clear"), event("FlushSlot"), event("WriteSuper", "superA"), *events]
        transcript.write_text(json.dumps({"schema": "fault-transcript-v1", "source": {"model": "SuperblockRecovery"}, "events": events}))
        done = subprocess.run(["python3", MODELS / "laplace/replay/replay.py", transcript, laplace], capture_output=True, text=True)
        assert done.returncode == 0, done
        return done.stdout

    assert "load returns 0, epoch 2;" in load(event("PowerCut"))
    assert "load returns 0, epoch 2;" in load({"op": "PowerCut", "changes": {"disk": {"superA": None}}})
    assert "epoch 0;" in load(event("Evict", "superA"), event("PowerCut"))
    assert "epoch 0;" in load(event("Quiesce"), event("PowerCut"))
