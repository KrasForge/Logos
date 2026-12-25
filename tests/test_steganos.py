"""Steganos Stage 1 verification and sabotage gates: TEE quotes, zkTLS/ZK receipts, and TLP disclosure."""

from __future__ import annotations

import base64
import copy
import json
from datetime import UTC, datetime, timedelta
from typing import Any

import pytest
from cryptography import x509
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec, ed25519
from cryptography.x509.oid import NameOID

from logos import cli, contracts, receipt
from logos.catalog import Catalog
from logos.mcp import server
from logos.mcp.access import LOCAL
from logos.mcp.tools import Service
from logos.runners import process, steganos

VERIFIED_AT = datetime(2026, 6, 15, 12, 0, 0, tzinfo=UTC)


def _b64(raw: bytes) -> str:
    return base64.b64encode(raw).decode("ascii")


def _pub_pem(private_key: Any) -> str:
    return private_key.public_key().public_bytes(
        serialization.Encoding.PEM,
        serialization.PublicFormat.SubjectPublicKeyInfo,
    ).decode("ascii")


def _cert_pem(cert: x509.Certificate) -> str:
    return cert.public_bytes(serialization.Encoding.PEM).decode("ascii")


def _make_ca_and_leaf(
    cn: str,
    *,
    san_dns: list[str] | None = None,
    not_before: datetime | None = None,
    not_after: datetime | None = None,
    self_signed_leaf: bool = False,
) -> tuple[x509.Certificate, ec.EllipticCurvePrivateKey, x509.Certificate]:
    ca_key = ec.generate_private_key(ec.SECP384R1())
    ca_name = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, f"{cn}-root-ca")])
    start = not_before or (VERIFIED_AT - timedelta(days=30))
    end = not_after or (VERIFIED_AT + timedelta(days=365))
    ca_cert = (
        x509.CertificateBuilder()
        .subject_name(ca_name)
        .issuer_name(ca_name)
        .public_key(ca_key.public_key())
        .serial_number(x509.random_serial_number())
        .not_valid_before(VERIFIED_AT - timedelta(days=60))
        .not_valid_after(VERIFIED_AT + timedelta(days=730))
        .add_extension(x509.BasicConstraints(ca=True, path_length=None), critical=True)
        .sign(ca_key, hashes.SHA384())
    )

    leaf_key = ec.generate_private_key(ec.SECP384R1())
    leaf_name = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, cn)])
    builder = (
        x509.CertificateBuilder()
        .subject_name(leaf_name)
        .issuer_name(leaf_name if self_signed_leaf else ca_name)
        .public_key(leaf_key.public_key())
        .serial_number(x509.random_serial_number())
        .not_valid_before(start)
        .not_valid_after(end)
        .add_extension(x509.BasicConstraints(ca=False, path_length=None), critical=True)
    )
    if san_dns:
        builder = builder.add_extension(
            x509.SubjectAlternativeName([x509.DNSName(name) for name in san_dns]),
            critical=False,
        )
    signer_key = leaf_key if self_signed_leaf else ca_key
    leaf_cert = builder.sign(signer_key, hashes.SHA384())
    return ca_cert, leaf_key, leaf_cert


def _build_tee_doc(
    kind: str,
    *,
    measurement: str | None = None,
    pinned_measurements: list[str] | None = None,
    with_cert_chain: bool = False,
) -> dict[str, Any]:
    platform = "intel_tdx" if kind == "tdx_quote" else "amd_sev_snp"
    meas = measurement or ("sha384:" + ("ab" if kind == "tdx_quote" else "cd") * 48)
    image_digest = "sha256:" + "11" * 32
    inputs_commitment = contracts.digest({"corpus": "redacted-incidents", "count": 3})
    verdict_digest = contracts.digest({"predicate": "distinct_sources >= 3", "verdict": "SUPPORTED"})
    report_data = steganos.compute_report_data(inputs_commitment, verdict_digest) + ("0" * 64)

    tee_quote: dict[str, Any] = {
        "platform": platform,
        "quote_version": 4 if kind == "tdx_quote" else 2,
        "measurement_digest": meas,
        "image_digest": image_digest,
        "inputs_commitment": inputs_commitment,
        "verdict_digest": verdict_digest,
        "report_data": report_data,
        "key_id": f"{platform}-hw-root-1",
        "tcb_version": "2026.06",
        "debug_disabled": True,
        "nonce": "n-20260615-01",
    }

    if with_cert_chain:
        ca_cert, leaf_key, leaf_cert = _make_ca_and_leaf(f"{platform}-endorsement")
        tee_quote["endorsement_cert_pem"] = _cert_pem(leaf_cert)
        sig = leaf_key.sign(steganos.canonical_tee_quote_body(tee_quote), ec.ECDSA(hashes.SHA384()))
        tee_quote["signature_b64"] = _b64(sig)
        pinned_key: dict[str, Any] = {
            "key_id": tee_quote["key_id"],
            "algorithm": "ecdsa_p384",
            "cert_pem": _cert_pem(ca_cert),
            "role": "hardware_root",
        }
    else:
        key = ed25519.Ed25519PrivateKey.generate()
        sig = key.sign(steganos.canonical_tee_quote_body(tee_quote))
        tee_quote["signature_b64"] = _b64(sig)
        pinned_key = {
            "key_id": tee_quote["key_id"],
            "algorithm": "ed25519",
            "public_key_pem": _pub_pem(key),
            "role": "hardware_root",
        }

    return {
        "contract": contracts.STEGANOS,
        "name": f"valid-{kind}",
        "kind": kind,
        "profile": "production",
        "verified_at": VERIFIED_AT.isoformat(),
        "trust_roots": {
            "pinned_keys": [pinned_key],
            "pinned_measurements": pinned_measurements if pinned_measurements is not None else [meas],
            "pinned_image_digests": [image_digest],
        },
        "tee_quote": tee_quote,
    }


def _build_zktls_doc(
    *,
    server_name: str = "api.exchange.example",
    with_server_cert: bool = True,
    notary_key: ed25519.Ed25519PrivateKey | None = None,
    pin_notary: bool = True,
    notary_test_only: bool = False,
    notary_self_signed: bool = False,
    cert_not_after: datetime | None = None,
    cert_san: list[str] | None = None,
    self_signed_server_cert: bool = False,
) -> dict[str, Any]:
    part0 = b"HTTP/1.1 200 OK\r\nSet-Cookie: session="
    secret_cookie = b"super-secret-cookie-value-9999"
    part2 = b"\r\nContent-Type: application/json\r\n\r\n{\"balance_ok\":true,\"account\":\"redacted\"}"
    total_len = len(part0) + len(secret_cookie) + len(part2)

    spans: list[dict[str, Any]] = [
        {"start": 0, "end": len(part0), "redacted": False, "revealed_bytes_b64": _b64(part0)},
        {
            "start": len(part0),
            "end": len(part0) + len(secret_cookie),
            "redacted": True,
            "commitment": contracts.digest(secret_cookie),
        },
        {
            "start": len(part0) + len(secret_cookie),
            "end": total_len,
            "redacted": False,
            "revealed_bytes_b64": _b64(part2),
        },
    ]
    tx_commitment = steganos.compute_transcript_commitment(total_len, spans)

    signer = notary_key or ed25519.Ed25519PrivateKey.generate()
    presentation: dict[str, Any] = {
        "notary_key_id": "notary-prod-1",
        "notary_public_key_pem": _pub_pem(signer),
        "server_name": server_name,
        "session_timestamp": VERIFIED_AT.isoformat(),
        "transcript": {
            "total_length": total_len,
            "transcript_commitment": tx_commitment,
            "direction": "recv",
            "redaction_mask": [[0, len(part0)], [len(part0) + len(secret_cookie), total_len]],
            "spans": spans,
        },
    }

    trust_roots: dict[str, Any] = {"pinned_keys": []}
    if pin_notary:
        entry: dict[str, Any] = {
            "key_id": "notary-prod-1",
            "algorithm": "ed25519",
            "public_key_pem": _pub_pem(signer),
            "role": "notary",
        }
        if notary_test_only:
            entry["test_only"] = True
        if notary_self_signed:
            entry["self_signed"] = True
        trust_roots["pinned_keys"].append(entry)

    if with_server_cert:
        ca_cert, _, leaf_cert = _make_ca_and_leaf(
            server_name,
            san_dns=cert_san or [server_name],
            not_after=cert_not_after,
            self_signed_leaf=self_signed_server_cert,
        )
        presentation["server_cert_chain_pem"] = [_cert_pem(leaf_cert)]
        presentation["server_cert_sha256"] = contracts.digest(leaf_cert.public_bytes(serialization.Encoding.DER))
        trust_roots["server_ca_pems"] = [_cert_pem(ca_cert)]

    sig = signer.sign(steganos.canonical_zktls_body(presentation))
    presentation["notary_signature_b64"] = _b64(sig)

    return {
        "contract": contracts.STEGANOS,
        "name": "zktls-balance-proof",
        "kind": "zktls_presentation",
        "profile": "production",
        "verified_at": VERIFIED_AT.isoformat(),
        "trust_roots": trust_roots,
        "zktls_presentation": presentation,
    }


def _build_zk_receipt_doc() -> dict[str, Any]:
    verifier_key = ed25519.Ed25519PrivateKey.generate()
    vk_digest = "sha256:" + "22" * 32
    public_inputs = {"predicate": "distinct_red_observations >= 3", "threshold": 3, "target_tlp": "GREEN"}
    proof_bytes = b"zk-proof-artifact-bytes-v1"

    zk_doc: dict[str, Any] = {
        "proof_system": "groth16",
        "circuit_id": "aggregate-threshold-v1",
        "vk_digest": vk_digest,
        "public_inputs": public_inputs,
        "public_inputs_digest": contracts.digest(public_inputs),
        "proof_digest": contracts.digest(proof_bytes),
        "proof_bytes_b64": _b64(proof_bytes),
        "verified": True,
        "verifier_key_id": "zk-verifier-prod-1",
    }
    zk_doc["verifier_signature_b64"] = _b64(verifier_key.sign(steganos.canonical_zk_receipt_body(zk_doc)))

    return {
        "contract": contracts.STEGANOS,
        "name": "zk-threshold-receipt",
        "kind": "zk_proof_receipt",
        "profile": "production",
        "verified_at": VERIFIED_AT.isoformat(),
        "trust_roots": {
            "pinned_keys": [
                {
                    "key_id": "zk-verifier-prod-1",
                    "algorithm": "ed25519",
                    "public_key_pem": _pub_pem(verifier_key),
                    "role": "zk_verifier",
                }
            ],
            "pinned_vk_digests": [vk_digest],
        },
        "zk_proof_receipt": zk_doc,
    }


# ---------------------------------------------------------------------------
# Valid verification paths + Bubblewrap sandbox + logos.receipt-v1 validity
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("kind", ["tdx_quote", "sev_snp_quote"])
@pytest.mark.parametrize("with_cert_chain", [False, True])
def test_valid_tee_quotes_proven_unbounded_in_sandbox(kind: str, with_cert_chain: bool):
    doc = _build_tee_doc(kind, with_cert_chain=with_cert_chain)
    found = steganos.run(doc)
    assert contracts.validate(found, contracts.RECEIPT) == found
    assert receipt.genuine(found)
    assert found["status"] == receipt.PROVEN
    assert found["bounds"] is None
    assert found["error"] is None
    assert found["counterexample"] is None
    assert found["subject"]["kind"] == "steganos"
    assert found["backend"]["name"] == "logos-steganos"
    assert found["backend"]["sandbox"] == process.sandbox()
    assert all(c["status"] == receipt.PROVEN for c in found["claims"])


def test_valid_zktls_presentation_and_zk_proof_receipt_proven_unbounded():
    zktls_receipt = steganos.run(_build_zktls_doc())
    assert receipt.genuine(zktls_receipt)
    assert zktls_receipt["status"] == receipt.PROVEN
    assert zktls_receipt["bounds"] is None
    assert zktls_receipt["backend"]["sandbox"] == process.sandbox()

    zk_receipt = steganos.run(_build_zk_receipt_doc())
    assert receipt.genuine(zk_receipt)
    assert zk_receipt["status"] == receipt.PROVEN
    assert zk_receipt["bounds"] is None


def test_valid_attested_bundle_with_redacted_tlp_red_commitments():
    doc = _build_tee_doc("tdx_quote")
    doc["kind"] = "attested_bundle"
    doc["name"] = "tlp-green-redacted-bundle"
    doc["tlp_disclosure"] = {
        "target_tlp": "TLP:GREEN",
        "bundle_mode": "redacted_attested",
        "disclosed_spans": [
            {
                "span_id": "red-incident-1",
                "source_tlp": "TLP:RED",
                "redacted": True,
                "commitment": contracts.digest(b"classified source 1"),
            },
            {
                "span_id": "green-summary-1",
                "source_tlp": "TLP:GREEN",
                "redacted": False,
                "body": "3 independent records observed indicator X",
            },
        ],
        "bundle_payload": {"predicate": "distinct_observations >= 3", "verdict": "SUPPORTED"},
    }
    found = steganos.run(doc)
    assert receipt.genuine(found)
    assert found["status"] == receipt.PROVEN
    assert any(c["name"] == "tlp_monotonic_disclosure" and c["status"] == receipt.PROVEN for c in found["claims"])


# ---------------------------------------------------------------------------
# Sabotage Gate 1: Mutate 1 byte of a revealed zkTLS HTTP response body
# ---------------------------------------------------------------------------

def test_sabotage_1_zktls_single_byte_mutation_refuted():
    doc = _build_zktls_doc()
    revealed_span = doc["zktls_presentation"]["transcript"]["spans"][2]
    original = bytearray(base64.b64decode(revealed_span["revealed_bytes_b64"]))
    # Flip a single byte in the HTTP JSON body ("true" -> "TrUe" / flip 1 bit)
    idx = original.index(b"true")
    original[idx] ^= 0x01
    revealed_span["revealed_bytes_b64"] = _b64(bytes(original))

    found = steganos.run(doc)
    assert contracts.validate(found, contracts.RECEIPT) == found
    assert receipt.genuine(found)
    assert found["status"] == receipt.REFUTED
    assert found["error"]["code"] == "ZKTLS_TRANSCRIPT_MISMATCH"
    assert found["counterexample"] is not None
    assert found["counterexample"]["steps"][0]["state"]["code"] == "ZKTLS_TRANSCRIPT_MISMATCH"


# ---------------------------------------------------------------------------
# Sabotage Gate 2: TEE quote (TDX & SEV-SNP) with unrecognized measurement
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("kind", ["tdx_quote", "sev_snp_quote"])
def test_sabotage_2_unrecognized_tee_measurement_refuted(kind: str):
    pinned = "sha384:" + "11" * 48
    unrecognized = "sha384:" + "ff" * 48
    doc = _build_tee_doc(kind, measurement=unrecognized, pinned_measurements=[pinned])

    found = steganos.run(doc)
    assert contracts.validate(found, contracts.RECEIPT) == found
    assert receipt.genuine(found)
    assert found["status"] == receipt.REFUTED
    assert found["error"]["code"] == "UNATTESTED_MEASUREMENT"
    assert found["counterexample"]["steps"][0]["state"]["measurement_digest"] == unrecognized


@pytest.mark.parametrize("kind", ["tdx_quote", "sev_snp_quote"])
def test_sabotage_2b_empty_measurement_allowlist_fails_closed(kind: str):
    doc = _build_tee_doc(kind, pinned_measurements=[])
    found = steganos.run(doc)
    assert found["status"] == receipt.REFUTED
    assert found["error"]["code"] == "UNATTESTED_MEASUREMENT"


# ---------------------------------------------------------------------------
# Sabotage Gate 3: TLP:RED span body inside a TLP:GREEN attested bundle
# ---------------------------------------------------------------------------

def test_sabotage_3_tlp_red_body_in_tlp_green_bundle_refuted():
    secret_body = "TOP-SECRET TLP:RED incident body that must never leak"
    doc = _build_tee_doc("tdx_quote")
    doc["kind"] = "attested_bundle"
    doc["name"] = "leaking-tlp-green-bundle"
    doc["tlp_disclosure"] = {
        "target_tlp": "GREEN",
        "bundle_mode": "redacted_attested",
        "disclosed_spans": [
            {
                "span_id": "red-incident-99",
                "source_tlp": "RED",
                "redacted": False,
                "body": secret_body,
            }
        ],
    }

    found = steganos.run(doc)
    assert contracts.validate(found, contracts.RECEIPT) == found
    assert receipt.genuine(found)
    assert found["status"] == receipt.REFUTED
    assert found["error"]["code"] == "TLP_LEAK_REFUSED"
    assert found["counterexample"]["steps"][0]["state"]["span_id"] == "red-incident-99"
    # Receipt/counterexample must never echo the leaked TLP:RED secret body
    assert secret_body not in json.dumps(found["counterexample"])


def test_sabotage_3b_tlp_red_marked_redacted_but_carrying_body_still_refuted():
    doc = {
        "contract": contracts.STEGANOS,
        "name": "sneaky-tlp-leak",
        "kind": "tlp_disclosure",
        "tlp_disclosure": {
            "target_tlp": "AMBER",
            "disclosed_spans": [
                {
                    "span_id": "strict-span",
                    "source_tlp": "AMBER+STRICT",
                    "redacted": True,
                    "body": "should have been stripped",
                    "commitment": "sha256:" + "aa" * 32,
                }
            ],
        },
    }
    found = steganos.run(doc)
    assert found["status"] == receipt.REFUTED
    assert found["error"]["code"] == "TLP_LEAK_REFUSED"


def test_sabotage_3c_tlp_plaintext_fingerprint_in_bundle_payload_refuted():
    secret = "classified-indicator-token-7741"
    doc = {
        "contract": contracts.STEGANOS,
        "name": "payload-fingerprint-leak",
        "kind": "tlp_disclosure",
        "tlp_disclosure": {
            "target_tlp": "CLEAR",
            "disclosed_spans": [
                {
                    "span_id": "red-span-1",
                    "source_tlp": "RED",
                    "redacted": True,
                    "commitment": contracts.digest(secret.encode()),
                }
            ],
            "bundle_payload": {"summary": f"accidentally copied {secret} into output"},
            "sensitive_fingerprints": [
                {"span_id": "red-span-1", "source_tlp": "RED", "plaintext": secret}
            ],
        },
    }
    found = steganos.run(doc)
    assert found["status"] == receipt.REFUTED
    assert found["error"]["code"] == "TLP_LEAK_REFUSED"


# ---------------------------------------------------------------------------
# Sabotage Gate 4: Self-signed / unpinned / test notary keys in production
# ---------------------------------------------------------------------------

def test_sabotage_4_unpinned_notary_key_refuted_in_production():
    doc = _build_zktls_doc(pin_notary=False)
    found = steganos.run(doc)
    assert found["status"] == receipt.REFUTED
    assert found["error"]["code"] == "UNPINNED_TRUST_ROOT"


def test_sabotage_4b_self_signed_and_test_only_notary_refused_in_production():
    for kwargs in ({"notary_self_signed": True}, {"notary_test_only": True}):
        doc = _build_zktls_doc(**kwargs)
        found = steganos.run(doc)
        assert found["status"] == receipt.REFUTED
        assert found["error"]["code"] == "UNPINNED_TRUST_ROOT"

    # Explicit development profile may permit pinned test_only keys
    dev_doc = _build_zktls_doc(notary_test_only=True)
    dev_doc["profile"] = "development"
    assert steganos.run(dev_doc)["status"] == receipt.PROVEN


def test_sabotage_4c_self_signed_notary_cert_refused_in_production():
    doc = _build_zktls_doc(with_server_cert=False)
    _, self_key, self_cert = _make_ca_and_leaf("rogue-notary", self_signed_leaf=True)
    doc["zktls_presentation"]["notary_cert_pem"] = _cert_pem(self_cert)
    doc["zktls_presentation"].pop("notary_public_key_pem", None)
    doc["zktls_presentation"]["notary_signature_b64"] = _b64(
        self_key.sign(steganos.canonical_zktls_body(doc["zktls_presentation"]), ec.ECDSA(hashes.SHA384()))
    )
    doc["trust_roots"]["pinned_keys"] = [
        {
            "key_id": "notary-prod-1",
            "algorithm": "ecdsa_p384",
            "public_key_pem": _pub_pem(self_key),
            "role": "notary",
        }
    ]
    found = steganos.run(doc)
    assert found["status"] == receipt.REFUTED
    assert found["error"]["code"] == "UNPINNED_TRUST_ROOT"


# ---------------------------------------------------------------------------
# Additional cryptographic integrity gates
# ---------------------------------------------------------------------------

def test_tee_report_data_mismatch_and_debug_enclave_refuted():
    doc = _build_tee_doc("tdx_quote")
    bad_report = copy.deepcopy(doc)
    # Re-sign with tampered report_data (valid signature, wrong report_data binding)
    signer = ed25519.Ed25519PrivateKey.generate()
    bad_report["trust_roots"]["pinned_keys"][0]["public_key_pem"] = _pub_pem(signer)
    bad_report["tee_quote"]["report_data"] = "ff" * 32 + "00" * 32
    bad_report["tee_quote"]["signature_b64"] = _b64(signer.sign(steganos.canonical_tee_quote_body(bad_report["tee_quote"])))
    found = steganos.run(bad_report)
    assert found["status"] == receipt.REFUTED
    assert found["error"]["code"] == "REPORT_DATA_MISMATCH"

    debug_doc = copy.deepcopy(doc)
    debug_doc["trust_roots"]["pinned_keys"][0]["public_key_pem"] = _pub_pem(signer)
    debug_doc["tee_quote"]["debug_disabled"] = False
    debug_doc["tee_quote"]["signature_b64"] = _b64(signer.sign(steganos.canonical_tee_quote_body(debug_doc["tee_quote"])))
    found_debug = steganos.run(debug_doc)
    assert found_debug["status"] == receipt.REFUTED
    assert found_debug["error"]["code"] == "DEBUG_ENCLAVE_REFUSED"


def test_zktls_server_cert_chain_failures_refuted():
    expired = _build_zktls_doc(cert_not_after=VERIFIED_AT - timedelta(days=1))
    assert steganos.run(expired)["error"]["code"] == "INVALID_CERTIFICATE_CHAIN"

    wrong_host = _build_zktls_doc(cert_san=["other.example.com"])
    assert steganos.run(wrong_host)["error"]["code"] == "INVALID_CERTIFICATE_CHAIN"

    self_signed = _build_zktls_doc(self_signed_server_cert=True)
    assert steganos.run(self_signed)["error"]["code"] == "INVALID_CERTIFICATE_CHAIN"


def test_zk_proof_receipt_tampered_inputs_and_unpinned_vk_refuted():
    doc = _build_zk_receipt_doc()
    tampered = copy.deepcopy(doc)
    tampered["zk_proof_receipt"]["public_inputs"]["threshold"] = 1
    found = steganos.run(tampered)
    assert found["status"] == receipt.REFUTED
    assert found["error"]["code"] in ("INVALID_SIGNATURE", "ZK_PROOF_INVALID")

    unpinned_vk = copy.deepcopy(doc)
    unpinned_vk["trust_roots"]["pinned_vk_digests"] = ["sha256:" + "99" * 32]
    found_vk = steganos.run(unpinned_vk)
    assert found_vk["status"] == receipt.REFUTED
    assert found_vk["error"]["code"] == "UNATTESTED_MEASUREMENT"


# ---------------------------------------------------------------------------
# CLI (`logos check-steganos`, `logos check`) & MCP tool integration
# ---------------------------------------------------------------------------

def test_cli_check_steganos_and_check(tmp_path, capsys):
    valid_path = tmp_path / "valid_tdx.json"
    valid_path.write_text(json.dumps(_build_tee_doc("tdx_quote")), encoding="utf-8")
    assert cli.main(["check-steganos", str(valid_path), "--json"]) == 0
    out = json.loads(capsys.readouterr().out)
    assert out["status"] == receipt.PROVEN
    assert out["backend"]["name"] == "logos-steganos"

    # Also works via generic `logos check <spec.json>`
    assert cli.main(["check", str(valid_path), "--json"]) == 0
    assert json.loads(capsys.readouterr().out)["status"] == receipt.PROVEN

    bad_path = tmp_path / "bad_tdx.json"
    bad_path.write_text(json.dumps(_build_tee_doc("tdx_quote", measurement="sha384:" + "ee" * 48, pinned_measurements=["sha384:" + "11" * 48])), encoding="utf-8")
    assert cli.main(["check-steganos", str(bad_path), "--json"]) == 1
    bad_out = json.loads(capsys.readouterr().out)
    assert bad_out["status"] == receipt.REFUTED
    assert bad_out["error"]["code"] == "UNATTESTED_MEASUREMENT"


def test_mcp_verify_steganos_attestation(tmp_path):
    service = Service(Catalog(), tmp_path / "spill")
    ok = server.run(service, LOCAL, "verify_steganos_attestation", {"check": _build_zktls_doc()})
    assert ok["status"] == receipt.PROVEN

    bad_doc = _build_tee_doc("sev_snp_quote", measurement="sha384:" + "00" * 48, pinned_measurements=["sha384:" + "11" * 48])
    refuted = server.run(service, LOCAL, "verify_steganos_attestation", {"check": bad_doc})
    assert refuted["status"] == receipt.REFUTED
    assert refuted["error"]["code"] == "UNATTESTED_MEASUREMENT"
