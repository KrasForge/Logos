"""Attested provenance and selective-disclosure verification inside the standard sandbox.

Verifies hardware TEE attestation quotes (Intel TDX, AMD SEV-SNP), external ZK proof receipts,
zkTLS transcript presentations, and monotonic TLP selective-disclosure manifests, emitting a
standard ``logos.receipt-v1`` (``PROVEN_UNBOUNDED`` when all checks pass, ``REFUTED`` when any
check fails).
"""

from __future__ import annotations

import base64
import binascii
import hashlib
import hmac
import json
import sys
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from datetime import UTC, datetime
from pathlib import Path
from typing import Any

from cryptography import x509
from cryptography.exceptions import InvalidSignature, UnsupportedAlgorithm
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec, ed25519, padding, rsa
from cryptography.x509.oid import ExtensionOID, NameOID

from .. import __version__
from ..contracts import STEGANOS, LogosError, canonical, digest, file_digest, load, validate
from ..counterexample import trace
from ..receipt import PROVEN, REFUTED, Backend, Outcome, Subject, claim, issue
from . import process
from .process import Limits

TLP_RANK: dict[str, int] = {
    "CLEAR": 0,
    "GREEN": 1,
    "AMBER": 2,
    "AMBER+STRICT": 3,
    "RED": 4,
}

_ERROR_PRIORITY: dict[str, int] = {
    "TLP_LEAK_REFUSED": 0,
    "UNATTESTED_MEASUREMENT": 1,
    "ZKTLS_TRANSCRIPT_MISMATCH": 2,
    "UNPINNED_TRUST_ROOT": 3,
    "INVALID_CERTIFICATE_CHAIN": 4,
    "REPORT_DATA_MISMATCH": 5,
    "DEBUG_ENCLAVE_REFUSED": 6,
    "INVALID_SIGNATURE": 7,
    "ZK_PROOF_INVALID": 8,
    "INVALID_ATTESTATION": 9,
}

_TEE_PLATFORM_BY_KIND = {
    "tdx_quote": "intel_tdx",
    "sev_snp_quote": "amd_sev_snp",
}

_TEE_EXCLUDED_FIELDS = frozenset({"signature_b64", "endorsement_cert_pem", "cert_chain_pem"})
_ZK_EXCLUDED_FIELDS = frozenset({"verifier_signature_b64", "verifier_public_key_pem", "verifier_cert_pem", "verifier_cert_chain_pem", "proof_bytes_b64"})


@dataclass(frozen=True)
class _Failure:
    claim_name: str
    code: str
    message: str
    witness: dict[str, Any]


def normalize_tlp(label: str) -> str:
    """Normalize ``TLP:GREEN`` or ``GREEN`` to its canonical uppercase TLP 2.0 level."""
    normalized = label.strip().upper()
    if normalized.startswith("TLP:"):
        normalized = normalized[4:]
    if normalized not in TLP_RANK:
        raise LogosError("INVALID_DOCUMENT", f"unknown TLP classification {label!r}")
    return normalized


def _parse_sha256_bytes(value: str) -> bytes:
    if not value.startswith("sha256:") or len(value) != 71:
        raise LogosError("INVALID_DOCUMENT", f"expected sha256:<64 hex>, got {value!r}")
    try:
        return bytes.fromhex(value[7:])
    except ValueError as error:
        raise LogosError("INVALID_DOCUMENT", f"invalid sha256 digest {value!r}") from error


def compute_report_data(inputs_commitment: str, verdict_digest: str) -> str:
    """Compute canonical 32-byte hex ``sha256(inputs_commitment || verdict_digest)``."""
    raw = _parse_sha256_bytes(inputs_commitment) + _parse_sha256_bytes(verdict_digest)
    return hashlib.sha256(raw).hexdigest()


def canonical_tee_quote_body(tee_quote: Mapping[str, Any]) -> bytes:
    """Canonical bytes signed by a hardware TEE quote endorsement key."""
    body = {k: v for k, v in tee_quote.items() if k not in _TEE_EXCLUDED_FIELDS}
    return canonical(body)


def _decode_b64(text: str) -> bytes | None:
    try:
        return base64.b64decode(text.encode("ascii"), validate=True)
    except (ValueError, binascii.Error, UnicodeEncodeError):
        return None


def _span_revealed_bytes(span: Mapping[str, Any]) -> bytes | None:
    if "revealed_bytes_b64" in span:
        return _decode_b64(span["revealed_bytes_b64"])
    if "revealed_text" in span:
        return str(span["revealed_text"]).encode("utf-8")
    return None


def compute_transcript_commitment(total_length: int, spans: Sequence[Mapping[str, Any]]) -> str:
    """Compute canonical SHA-256 commitment over a contiguous byte-range partition of a TLS transcript.

    For each span ``[start, end)``, the committed leaf digest is ``sha256(raw_bytes)`` whether the
    span is later presented in plaintext (``redacted=False``) or kept hidden (``redacted=True`` with
    ``commitment``). Mutating any revealed byte or offset changes the commitment.
    """
    ranges: list[list[Any]] = []
    for span in sorted(spans, key=lambda s: (s["start"], s["end"])):
        if span["redacted"]:
            leaf = str(span["commitment"])
        else:
            raw = _span_revealed_bytes(span)
            if raw is None:
                raise LogosError("INVALID_DOCUMENT", "revealed span requires revealed_bytes_b64 or revealed_text")
            leaf = digest(raw)
        ranges.append([int(span["start"]), int(span["end"]), leaf])
    return digest({"total_length": int(total_length), "ranges": ranges})


def canonical_zktls_body(presentation: Mapping[str, Any]) -> bytes:
    """Canonical bytes signed by a zkTLS notary over the session transcript commitment."""
    transcript = presentation["transcript"]
    body: dict[str, Any] = {
        "notary_key_id": presentation["notary_key_id"],
        "server_name": presentation["server_name"],
        "total_length": transcript["total_length"],
        "transcript_commitment": transcript["transcript_commitment"],
    }
    if "direction" in transcript:
        body["direction"] = transcript["direction"]
    if "session_timestamp" in presentation:
        body["session_timestamp"] = presentation["session_timestamp"]
    if "server_cert_sha256" in presentation:
        body["server_cert_sha256"] = presentation["server_cert_sha256"]
    return canonical(body)


def canonical_zk_receipt_body(receipt_doc: Mapping[str, Any]) -> bytes:
    """Canonical bytes signed by an external ZK proof verifier."""
    body = {k: v for k, v in receipt_doc.items() if k not in _ZK_EXCLUDED_FIELDS}
    return canonical(body)


def _parse_utc(text: str | None) -> datetime:
    if not text:
        return datetime.now(UTC)
    parsed = datetime.fromisoformat(text.replace("Z", "+00:00"))
    return parsed if parsed.tzinfo is not None else parsed.replace(tzinfo=UTC)


def _public_key_der(key: Any) -> bytes:
    encoded: bytes = key.public_bytes(serialization.Encoding.DER, serialization.PublicFormat.SubjectPublicKeyInfo)
    return encoded


def _load_public_key(pem: str) -> Any:
    return serialization.load_pem_public_key(pem.encode("utf-8"))


def _load_cert(pem: str) -> x509.Certificate:
    return x509.load_pem_x509_certificate(pem.encode("utf-8"))


def _verify_signature(public_key: Any, signature_b64: str, message: bytes, algorithm: str | None = None) -> tuple[bool, str]:
    signature = _decode_b64(signature_b64)
    if signature is None:
        return False, "signature_b64 is not valid base64"
    try:
        if isinstance(public_key, ed25519.Ed25519PublicKey):
            if algorithm is not None and algorithm != "ed25519":
                return False, f"key algorithm ed25519 does not match declared {algorithm}"
            public_key.verify(signature, message)
            return True, ""
        if isinstance(public_key, ec.EllipticCurvePublicKey):
            curve = public_key.curve.name
            if curve == "secp256r1":
                if algorithm is not None and algorithm != "ecdsa_p256":
                    return False, f"key algorithm ecdsa_p256 does not match declared {algorithm}"
                public_key.verify(signature, message, ec.ECDSA(hashes.SHA256()))
                return True, ""
            if curve == "secp384r1":
                if algorithm is not None and algorithm != "ecdsa_p384":
                    return False, f"key algorithm ecdsa_p384 does not match declared {algorithm}"
                public_key.verify(signature, message, ec.ECDSA(hashes.SHA384()))
                return True, ""
            return False, f"unsupported elliptic curve {curve}"
        if isinstance(public_key, rsa.RSAPublicKey):
            if algorithm == "rsa_pkcs1v15_sha256":
                public_key.verify(signature, message, padding.PKCS1v15(), hashes.SHA256())
                return True, ""
            if algorithm in (None, "rsa_pss_sha256"):
                public_key.verify(
                    signature,
                    message,
                    padding.PSS(mgf=padding.MGF1(hashes.SHA256()), salt_length=padding.PSS.MAX_LENGTH),
                    hashes.SHA256(),
                )
                return True, ""
            return False, f"key algorithm rsa does not match declared {algorithm}"
        return False, f"unsupported public key type {type(public_key).__name__}"
    except (InvalidSignature, UnsupportedAlgorithm, ValueError) as error:
        return False, str(error) or "signature verification failed"


def _cert_is_ca(cert: x509.Certificate) -> bool:
    try:
        bc = cert.extensions.get_extension_for_oid(ExtensionOID.BASIC_CONSTRAINTS).value
        return isinstance(bc, x509.BasicConstraints) and bc.ca
    except x509.ExtensionNotFound:
        return False


def _cert_time_valid(cert: x509.Certificate, at: datetime) -> bool:
    return cert.not_valid_before_utc <= at <= cert.not_valid_after_utc


def _verify_cert_chain(
    chain_pems: Sequence[str],
    ca_certs: Sequence[x509.Certificate],
    at: datetime,
    *,
    expected_hostname: str | None = None,
) -> tuple[x509.Certificate | None, str]:
    if not chain_pems:
        return None, "certificate chain is empty"
    if not ca_certs:
        return None, "no pinned CA certificates configured"
    try:
        certs = [_load_cert(pem) for pem in chain_pems]
    except ValueError as error:
        return None, f"unparseable certificate: {error}"

    for index, cert in enumerate(certs):
        if not _cert_time_valid(cert, at):
            return None, f"certificate {index} ({cert.subject.rfc4514_string()}) is expired or not yet valid"

    leaf = certs[0]
    if expected_hostname is not None and not _hostname_matches(leaf, expected_hostname):
        return None, f"certificate does not match server_name {expected_hostname!r}"

    # Verify links within the provided chain (leaf -> intermediate(s))
    for i in range(len(certs) - 1):
        child, issuer = certs[i], certs[i + 1]
        if not _cert_is_ca(issuer):
            return None, f"intermediate certificate {i + 1} lacks CA basic constraints"
        try:
            child.verify_directly_issued_by(issuer)
        except (ValueError, TypeError, InvalidSignature) as error:
            return None, f"certificate chain broken at link {i}: {error}"

    # The top certificate in the chain must either be a pinned CA or be directly issued by one
    top = certs[-1]
    top_der = top.public_bytes(serialization.Encoding.DER)
    for ca in ca_certs:
        if not _cert_time_valid(ca, at) or not _cert_is_ca(ca):
            continue
        if len(certs) > 1 and hmac.compare_digest(top_der, ca.public_bytes(serialization.Encoding.DER)):
            return leaf, ""
        try:
            top.verify_directly_issued_by(ca)
            return leaf, ""
        except (ValueError, TypeError, InvalidSignature):
            continue

    if leaf.issuer == leaf.subject:
        return None, "self-signed certificate is not anchored to a pinned CA"
    return None, "certificate chain does not terminate at a pinned CA"


def _hostname_matches(cert: x509.Certificate, hostname: str) -> bool:
    target = hostname.strip().lower().rstrip(".")
    names: list[str] = []
    try:
        san = cert.extensions.get_extension_for_oid(ExtensionOID.SUBJECT_ALTERNATIVE_NAME).value
        if isinstance(san, x509.SubjectAlternativeName):
            names = [n.lower().rstrip(".") for n in san.get_values_for_type(x509.DNSName)]
    except x509.ExtensionNotFound:
        names = []
    if not names:
        cn_attrs = cert.subject.get_attributes_for_oid(NameOID.COMMON_NAME)
        names = [str(a.value).lower().rstrip(".") for a in cn_attrs]
    for pattern in names:
        if pattern == target:
            return True
        if pattern.startswith("*.") and "." in target:
            suffix = pattern[1:]  # ".example.com"
            left, _, _ = target.partition(".")
            if left and target.endswith(suffix) and target.count(".") == pattern.count("."):
                return True
    return False


def _resolve_pinned_signer(
    key_id: str,
    role: str,
    trust_roots: Mapping[str, Any],
    profile: str,
    at: datetime,
    *,
    inline_public_key_pem: str | None = None,
    inline_cert_pem: str | None = None,
    inline_cert_chain_pem: Sequence[str] = (),
) -> tuple[Any | None, str | None, str, str]:
    """Resolve a trusted verification key for ``key_id``.

    Returns ``(public_key, declared_algorithm, error_code, error_message)``.
    In ``production`` profile, unpinned, self-signed, or ``test_only`` keys are always refused.
    """
    pinned_keys = trust_roots.get("pinned_keys") or []
    entry = next((k for k in pinned_keys if k.get("key_id") == key_id), None)
    if entry is None:
        return None, None, "UNPINNED_TRUST_ROOT", f"key_id {key_id!r} is not in pinned_keys"

    entry_role = entry.get("role", "any")
    if entry_role not in ("any", role):
        return None, None, "UNPINNED_TRUST_ROOT", f"key_id {key_id!r} has role {entry_role!r}, expected {role!r}"

    if profile == "production" and entry.get("test_only", False):
        return None, None, "UNPINNED_TRUST_ROOT", f"test_only key {key_id!r} is refused in production profile"
    if profile == "production" and entry.get("self_signed", False):
        return None, None, "UNPINNED_TRUST_ROOT", f"self-signed key {key_id!r} is refused in production profile"

    algorithm: str | None = entry.get("algorithm")

    # Path 1: Pinned CA cert verifying an endorsement/notary/verifier leaf certificate chain
    if "cert_pem" in entry:
        try:
            pinned_cert = _load_cert(entry["cert_pem"])
        except ValueError as error:
            return None, None, "UNPINNED_TRUST_ROOT", f"pinned cert for {key_id!r} is invalid: {error}"
        if inline_cert_pem is not None:
            chain = [inline_cert_pem, *inline_cert_chain_pem]
            leaf, why = _verify_cert_chain(chain, [pinned_cert], at)
            if leaf is None:
                code = "UNPINNED_TRUST_ROOT" if "self-signed" in why or "anchored" in why or "pinned CA" in why else "INVALID_CERTIFICATE_CHAIN"
                return None, None, code, why
            return leaf.public_key(), algorithm, "", ""
        if not _cert_time_valid(pinned_cert, at):
            return None, None, "INVALID_CERTIFICATE_CHAIN", f"pinned certificate for {key_id!r} is expired or not yet valid"
        pub = pinned_cert.public_key()
    elif "public_key_pem" in entry:
        try:
            pub = _load_public_key(entry["public_key_pem"])
        except ValueError as error:
            return None, None, "UNPINNED_TRUST_ROOT", f"pinned public key for {key_id!r} is invalid: {error}"
        if inline_cert_pem is not None:
            try:
                leaf = _load_cert(inline_cert_pem)
            except ValueError as error:
                return None, None, "INVALID_CERTIFICATE_CHAIN", f"inline certificate is invalid: {error}"
            if leaf.issuer == leaf.subject and profile == "production":
                return None, None, "UNPINNED_TRUST_ROOT", "self-signed leaf certificate is refused in production profile"
            if not hmac.compare_digest(_public_key_der(leaf.public_key()), _public_key_der(pub)):
                return None, None, "UNPINNED_TRUST_ROOT", "inline certificate public key does not match pinned key"
    else:
        return None, None, "UNPINNED_TRUST_ROOT", f"pinned key {key_id!r} has neither public_key_pem nor cert_pem"

    if inline_public_key_pem is not None:
        try:
            inline_pub = _load_public_key(inline_public_key_pem)
        except ValueError as error:
            return None, None, "UNPINNED_TRUST_ROOT", f"inline public key is invalid: {error}"
        if not hmac.compare_digest(_public_key_der(inline_pub), _public_key_der(pub)):
            return None, None, "UNPINNED_TRUST_ROOT", f"inline public key does not match pinned key {key_id!r}"

    return pub, algorithm, "", ""


def _check_tee_quote(
    kind: str,
    tee_quote: Mapping[str, Any],
    trust_roots: Mapping[str, Any],
    profile: str,
    at: datetime,
) -> tuple[list[dict[str, Any]], list[_Failure], dict[str, Any]]:
    claims: list[dict[str, Any]] = []
    failures: list[_Failure] = []

    def record(name: str, ok: bool, code: str = "", message: str = "", witness: dict[str, Any] | None = None) -> None:
        if ok:
            claims.append(claim(name, PROVEN))
        else:
            claims.append(claim(name, REFUTED, f"{code}: {message}"))
            failures.append(_Failure(name, code, message, witness or {"code": code, "reason": message}))

    platform = tee_quote["platform"]
    expected_platform = _TEE_PLATFORM_BY_KIND.get(kind)
    if expected_platform is not None:
        record(
            "tee_platform_match",
            platform == expected_platform,
            "INVALID_ATTESTATION",
            f"expected platform {expected_platform!r} for {kind}, got {platform!r}",
            {"code": "INVALID_ATTESTATION", "expected_platform": expected_platform, "actual_platform": platform},
        )

    debug_disabled = tee_quote.get("debug_disabled", True)
    record(
        "tee_debug_disabled",
        bool(debug_disabled),
        "DEBUG_ENCLAVE_REFUSED",
        "debug-enabled TEE enclave quotes are refused",
        {"code": "DEBUG_ENCLAVE_REFUSED", "platform": platform, "debug_disabled": False},
    )

    pub, alg, root_code, root_msg = _resolve_pinned_signer(
        tee_quote["key_id"],
        "hardware_root",
        trust_roots,
        profile,
        at,
        inline_cert_pem=tee_quote.get("endorsement_cert_pem"),
        inline_cert_chain_pem=tee_quote.get("cert_chain_pem") or (),
    )
    record(
        "tee_trust_root_pinned",
        pub is not None,
        root_code or "UNPINNED_TRUST_ROOT",
        root_msg,
        {"code": root_code or "UNPINNED_TRUST_ROOT", "key_id": tee_quote["key_id"], "profile": profile, "reason": root_msg},
    )

    if pub is not None:
        sig_ok, sig_msg = _verify_signature(pub, tee_quote["signature_b64"], canonical_tee_quote_body(tee_quote), alg)
        record(
            "tee_quote_signature",
            sig_ok,
            "INVALID_SIGNATURE",
            sig_msg or "TEE quote signature verification failed",
            {"code": "INVALID_SIGNATURE", "key_id": tee_quote["key_id"], "platform": platform, "reason": sig_msg},
        )
    else:
        record(
            "tee_quote_signature",
            False,
            "UNPINNED_TRUST_ROOT",
            "cannot verify quote signature without a pinned trust root",
            {"code": "UNPINNED_TRUST_ROOT", "key_id": tee_quote["key_id"]},
        )

    pinned_measurements = {m.lower() for m in (trust_roots.get("pinned_measurements") or ())}
    measurement = tee_quote["measurement_digest"].lower()
    meas_ok = bool(pinned_measurements) and measurement in pinned_measurements
    meas_msg = (
        "no pinned_measurements configured"
        if not pinned_measurements
        else f"measurement_digest {measurement} is not in pinned_measurements allowlist"
    )
    record(
        "tee_measurement_allowlist",
        meas_ok,
        "UNATTESTED_MEASUREMENT",
        meas_msg,
        {
            "code": "UNATTESTED_MEASUREMENT",
            "platform": platform,
            "measurement_digest": measurement,
            "pinned_count": len(pinned_measurements),
        },
    )

    if "image_digest" in tee_quote:
        image_digest = tee_quote["image_digest"].lower()
        allowed_images = {d.lower() for d in (trust_roots.get("pinned_image_digests") or trust_roots.get("pinned_measurements") or ())}
        img_ok = bool(allowed_images) and image_digest in allowed_images
        record(
            "tee_image_digest_allowlist",
            img_ok,
            "UNATTESTED_MEASUREMENT",
            f"image_digest {image_digest} is not in pinned allowlist",
            {"code": "UNATTESTED_MEASUREMENT", "platform": platform, "image_digest": image_digest},
        )

    expected_report = compute_report_data(tee_quote["inputs_commitment"], tee_quote["verdict_digest"])
    actual_report = tee_quote["report_data"].lower()
    if actual_report.startswith("sha256:"):
        actual_hex = actual_report[7:]
        report_ok = hmac.compare_digest(actual_hex, expected_report)
    elif len(actual_report) == 64:
        report_ok = hmac.compare_digest(actual_report, expected_report)
    elif len(actual_report) == 128:
        report_ok = hmac.compare_digest(actual_report[:64], expected_report) and hmac.compare_digest(actual_report[64:], "0" * 64)
    else:
        report_ok = False
    record(
        "tee_report_data_binding",
        report_ok,
        "REPORT_DATA_MISMATCH",
        "report_data does not bind sha256(inputs_commitment || verdict_digest)",
        {
            "code": "REPORT_DATA_MISMATCH",
            "platform": platform,
            "expected_prefix": expected_report,
            "actual_report_data": actual_report,
        },
    )

    summary = {
        "platform": platform,
        "measurement_digest": measurement,
        "inputs_commitment": tee_quote["inputs_commitment"],
        "verdict_digest": tee_quote["verdict_digest"],
        "key_id": tee_quote["key_id"],
    }
    return claims, failures, summary


def _verify_transcript(transcript: Mapping[str, Any]) -> tuple[bool, str, dict[str, Any], int]:
    total_length = int(transcript["total_length"])
    expected_commitment = str(transcript["transcript_commitment"]).lower()
    spans = list(transcript["spans"])
    ordered = sorted(spans, key=lambda s: (int(s["start"]), int(s["end"])))

    cursor = 0
    revealed_intervals: list[list[int]] = []
    recomputed_ranges: list[list[Any]] = []

    for index, span in enumerate(ordered):
        start, end, redacted = int(span["start"]), int(span["end"]), bool(span["redacted"])
        if start < 0 or end <= start or end > total_length:
            return False, f"span {index} has invalid byte range [{start}, {end}) for total_length {total_length}", {
                "code": "ZKTLS_TRANSCRIPT_MISMATCH",
                "span_index": index,
                "start": start,
                "end": end,
                "total_length": total_length,
            }, 0
        if start != cursor:
            return False, f"transcript spans are not contiguous at offset {cursor} (next span starts at {start})", {
                "code": "ZKTLS_TRANSCRIPT_MISMATCH",
                "expected_offset": cursor,
                "actual_offset": start,
            }, 0
        cursor = end

        if redacted:
            if "revealed_bytes_b64" in span or "revealed_text" in span:
                return False, f"redacted span [{start}, {end}) must not carry revealed plaintext", {
                    "code": "ZKTLS_TRANSCRIPT_MISMATCH",
                    "start": start,
                    "end": end,
                }, 0
            if "commitment" not in span:
                return False, f"redacted span [{start}, {end}) is missing its commitment", {
                    "code": "ZKTLS_TRANSCRIPT_MISMATCH",
                    "start": start,
                    "end": end,
                }, 0
            leaf_digest = str(span["commitment"]).lower()
        else:
            raw = _span_revealed_bytes(span)
            if raw is None:
                return False, f"revealed span [{start}, {end}) has missing or invalid revealed bytes", {
                    "code": "ZKTLS_TRANSCRIPT_MISMATCH",
                    "start": start,
                    "end": end,
                }, 0
            if len(raw) != end - start:
                return False, f"revealed span [{start}, {end}) byte length {len(raw)} does not match range length {end - start}", {
                    "code": "ZKTLS_TRANSCRIPT_MISMATCH",
                    "start": start,
                    "end": end,
                    "expected_bytes": end - start,
                    "actual_bytes": len(raw),
                }, 0
            leaf_digest = digest(raw)
            if "commitment" in span and not hmac.compare_digest(leaf_digest, str(span["commitment"]).lower()):
                return False, f"revealed span [{start}, {end}) bytes do not match span commitment", {
                    "code": "ZKTLS_TRANSCRIPT_MISMATCH",
                    "start": start,
                    "end": end,
                    "expected_commitment": str(span["commitment"]).lower(),
                    "actual_commitment": leaf_digest,
                }, 0
            revealed_intervals.append([start, end])

        recomputed_ranges.append([start, end, leaf_digest])

    if cursor != total_length:
        return False, f"transcript spans end at {cursor}, expected total_length {total_length}", {
            "code": "ZKTLS_TRANSCRIPT_MISMATCH",
            "covered_bytes": cursor,
            "total_length": total_length,
        }, 0

    if "redaction_mask" in transcript:
        declared_mask = sorted([int(r[0]), int(r[1])] for r in transcript["redaction_mask"])
        if declared_mask != revealed_intervals:
            return False, "redaction_mask does not match revealed byte ranges", {
                "code": "ZKTLS_TRANSCRIPT_MISMATCH",
                "declared_mask": declared_mask,
                "revealed_intervals": revealed_intervals,
            }, 0

    recomputed = digest({"total_length": total_length, "ranges": recomputed_ranges})
    if not hmac.compare_digest(recomputed, expected_commitment):
        return False, "recomputed transcript commitment does not match notary-signed transcript_commitment", {
            "code": "ZKTLS_TRANSCRIPT_MISMATCH",
            "expected_commitment": expected_commitment,
            "recomputed_commitment": recomputed,
        }, 0

    return True, "", {}, len(revealed_intervals)


def _check_zktls(
    presentation: Mapping[str, Any],
    trust_roots: Mapping[str, Any],
    profile: str,
    at: datetime,
) -> tuple[list[dict[str, Any]], list[_Failure], dict[str, Any]]:
    claims: list[dict[str, Any]] = []
    failures: list[_Failure] = []

    def record(name: str, ok: bool, code: str = "", message: str = "", witness: dict[str, Any] | None = None) -> None:
        if ok:
            claims.append(claim(name, PROVEN))
        else:
            claims.append(claim(name, REFUTED, f"{code}: {message}"))
            failures.append(_Failure(name, code, message, witness or {"code": code, "reason": message}))

    pub, alg, root_code, root_msg = _resolve_pinned_signer(
        presentation["notary_key_id"],
        "notary",
        trust_roots,
        profile,
        at,
        inline_public_key_pem=presentation.get("notary_public_key_pem"),
        inline_cert_pem=presentation.get("notary_cert_pem"),
        inline_cert_chain_pem=presentation.get("notary_cert_chain_pem") or (),
    )
    record(
        "zktls_notary_trust_root",
        pub is not None,
        root_code or "UNPINNED_TRUST_ROOT",
        root_msg,
        {"code": root_code or "UNPINNED_TRUST_ROOT", "notary_key_id": presentation["notary_key_id"], "profile": profile, "reason": root_msg},
    )

    if pub is not None:
        sig_ok, sig_msg = _verify_signature(pub, presentation["notary_signature_b64"], canonical_zktls_body(presentation), alg)
        record(
            "zktls_notary_signature",
            sig_ok,
            "INVALID_SIGNATURE",
            sig_msg or "notary signature verification failed",
            {"code": "INVALID_SIGNATURE", "notary_key_id": presentation["notary_key_id"], "reason": sig_msg},
        )
    else:
        record(
            "zktls_notary_signature",
            False,
            "UNPINNED_TRUST_ROOT",
            "cannot verify notary signature without a pinned trust root",
            {"code": "UNPINNED_TRUST_ROOT", "notary_key_id": presentation["notary_key_id"]},
        )

    server_ca_pems = trust_roots.get("server_ca_pems") or ()
    server_chain = presentation.get("server_cert_chain_pem") or ()
    if server_chain or server_ca_pems:
        try:
            ca_certs = [_load_cert(pem) for pem in server_ca_pems]
        except ValueError as error:
            ca_certs = []
            cert_ok, cert_msg = False, f"invalid pinned server CA certificate: {error}"
        else:
            leaf, cert_msg = _verify_cert_chain(server_chain, ca_certs, at, expected_hostname=presentation["server_name"])
            cert_ok = leaf is not None
            if leaf is not None and "server_cert_sha256" in presentation:
                leaf_fp = digest(leaf.public_bytes(serialization.Encoding.DER))
                if not hmac.compare_digest(leaf_fp, str(presentation["server_cert_sha256"]).lower()):
                    cert_ok = False
                    cert_msg = "leaf server certificate SHA-256 does not match notary-signed server_cert_sha256"
        record(
            "zktls_server_certificate_chain",
            cert_ok,
            "INVALID_CERTIFICATE_CHAIN",
            cert_msg,
            {"code": "INVALID_CERTIFICATE_CHAIN", "server_name": presentation["server_name"], "reason": cert_msg},
        )

    tx_ok, tx_msg, tx_witness, revealed_count = _verify_transcript(presentation["transcript"])
    record(
        "zktls_transcript_commitment",
        tx_ok,
        "ZKTLS_TRANSCRIPT_MISMATCH",
        tx_msg,
        tx_witness,
    )

    summary = {
        "server_name": presentation["server_name"],
        "notary_key_id": presentation["notary_key_id"],
        "transcript_commitment": presentation["transcript"]["transcript_commitment"],
        "total_length": presentation["transcript"]["total_length"],
        "revealed_spans": revealed_count,
    }
    return claims, failures, summary


def _check_zk_proof_receipt(
    receipt_doc: Mapping[str, Any],
    trust_roots: Mapping[str, Any],
    profile: str,
    at: datetime,
) -> tuple[list[dict[str, Any]], list[_Failure], dict[str, Any]]:
    claims: list[dict[str, Any]] = []
    failures: list[_Failure] = []

    def record(name: str, ok: bool, code: str = "", message: str = "", witness: dict[str, Any] | None = None) -> None:
        if ok:
            claims.append(claim(name, PROVEN))
        else:
            claims.append(claim(name, REFUTED, f"{code}: {message}"))
            failures.append(_Failure(name, code, message, witness or {"code": code, "reason": message}))

    pub, alg, root_code, root_msg = _resolve_pinned_signer(
        receipt_doc["verifier_key_id"],
        "zk_verifier",
        trust_roots,
        profile,
        at,
        inline_public_key_pem=receipt_doc.get("verifier_public_key_pem"),
        inline_cert_pem=receipt_doc.get("verifier_cert_pem"),
        inline_cert_chain_pem=receipt_doc.get("verifier_cert_chain_pem") or (),
    )
    record(
        "zk_verifier_trust_root",
        pub is not None,
        root_code or "UNPINNED_TRUST_ROOT",
        root_msg,
        {"code": root_code or "UNPINNED_TRUST_ROOT", "verifier_key_id": receipt_doc["verifier_key_id"], "profile": profile, "reason": root_msg},
    )

    if pub is not None:
        sig_ok, sig_msg = _verify_signature(pub, receipt_doc["verifier_signature_b64"], canonical_zk_receipt_body(receipt_doc), alg)
        record(
            "zk_verifier_signature",
            sig_ok,
            "INVALID_SIGNATURE",
            sig_msg or "ZK verifier signature verification failed",
            {"code": "INVALID_SIGNATURE", "verifier_key_id": receipt_doc["verifier_key_id"], "reason": sig_msg},
        )
    else:
        record(
            "zk_verifier_signature",
            False,
            "UNPINNED_TRUST_ROOT",
            "cannot verify ZK verifier signature without a pinned trust root",
            {"code": "UNPINNED_TRUST_ROOT", "verifier_key_id": receipt_doc["verifier_key_id"]},
        )

    record(
        "zk_proof_verified_flag",
        bool(receipt_doc["verified"]),
        "ZK_PROOF_INVALID",
        "ZK verifier receipt reports verified=false",
        {"code": "ZK_PROOF_INVALID", "circuit_id": receipt_doc["circuit_id"], "verified": False},
    )

    expected_inputs_digest = digest(receipt_doc["public_inputs"])
    actual_inputs_digest = str(receipt_doc["public_inputs_digest"]).lower()
    record(
        "zk_public_inputs_binding",
        hmac.compare_digest(expected_inputs_digest, actual_inputs_digest),
        "ZK_PROOF_INVALID",
        "public_inputs_digest does not match canonical digest of public_inputs",
        {"code": "ZK_PROOF_INVALID", "expected_digest": expected_inputs_digest, "actual_digest": actual_inputs_digest},
    )

    if "proof_bytes_b64" in receipt_doc:
        raw_proof = _decode_b64(receipt_doc["proof_bytes_b64"])
        actual_proof_digest = digest(raw_proof) if raw_proof is not None else ""
        expected_proof_digest = str(receipt_doc["proof_digest"]).lower()
        record(
            "zk_proof_bytes_binding",
            raw_proof is not None and hmac.compare_digest(actual_proof_digest, expected_proof_digest),
            "ZK_PROOF_INVALID",
            "proof_bytes_b64 does not match proof_digest",
            {"code": "ZK_PROOF_INVALID", "expected_digest": expected_proof_digest, "actual_digest": actual_proof_digest},
        )

    pinned_vks = {d.lower() for d in (trust_roots.get("pinned_vk_digests") or trust_roots.get("pinned_measurements") or ())}
    if pinned_vks:
        vk_digest = str(receipt_doc["vk_digest"]).lower()
        record(
            "zk_vk_allowlist",
            vk_digest in pinned_vks,
            "UNATTESTED_MEASUREMENT",
            f"vk_digest {vk_digest} is not in pinned allowlist",
            {"code": "UNATTESTED_MEASUREMENT", "circuit_id": receipt_doc["circuit_id"], "vk_digest": vk_digest},
        )

    summary = {
        "proof_system": receipt_doc["proof_system"],
        "circuit_id": receipt_doc["circuit_id"],
        "vk_digest": receipt_doc["vk_digest"],
        "public_inputs_digest": actual_inputs_digest,
        "verifier_key_id": receipt_doc["verifier_key_id"],
    }
    return claims, failures, summary


def _scan_payload_for_nested_leaks(payload: Any, target_rank: int) -> dict[str, Any] | None:
    """Recursively check whether ``bundle_payload`` embeds an unredacted higher-TLP span object."""
    if isinstance(payload, Mapping):
        raw_tlp = payload.get("source_tlp") or payload.get("tlp")
        if isinstance(raw_tlp, str):
            norm = raw_tlp.strip().upper()
            if norm.startswith("TLP:"):
                norm = norm[4:]
            if norm in TLP_RANK and TLP_RANK[norm] > target_rank:
                for field in ("body", "text", "plaintext", "body_b64", "raw_body"):
                    val = payload.get(field)
                    if isinstance(val, str) and val != "":
                        return {
                            "code": "TLP_LEAK_REFUSED",
                            "span_id": str(payload.get("span_id") or payload.get("id") or "<nested>"),
                            "source_tlp": norm,
                            "field": field,
                            "body_length": len(val),
                        }
        for value in payload.values():
            found = _scan_payload_for_nested_leaks(value, target_rank)
            if found is not None:
                return found
    elif isinstance(payload, list):
        for item in payload:
            found = _scan_payload_for_nested_leaks(item, target_rank)
            if found is not None:
                return found
    return None


def _check_tlp_disclosure(tlp_doc: Mapping[str, Any]) -> tuple[list[dict[str, Any]], list[_Failure], dict[str, Any]]:
    claims: list[dict[str, Any]] = []
    failures: list[_Failure] = []

    target_tlp = normalize_tlp(tlp_doc["target_tlp"])
    target_rank = TLP_RANK[target_tlp]
    spans = list(tlp_doc["disclosed_spans"])

    leak_witness: dict[str, Any] | None = None
    leak_reason = ""
    redacted_higher = 0

    for span in spans:
        span_id = str(span["span_id"])
        source_tlp = normalize_tlp(span["source_tlp"])
        source_rank = TLP_RANK[source_tlp]
        redacted = bool(span.get("redacted", False))
        body = span.get("body")
        body_b64 = span.get("body_b64")
        has_plaintext = (isinstance(body, str) and body != "") or (isinstance(body_b64, str) and body_b64 != "")

        if source_rank > target_rank:
            if not redacted or has_plaintext:
                leak_reason = f"span {span_id!r} ({source_tlp}) leaks unredacted plaintext into {target_tlp} bundle"
                leak_witness = {
                    "code": "TLP_LEAK_REFUSED",
                    "span_id": span_id,
                    "source_tlp": source_tlp,
                    "target_tlp": target_tlp,
                    "redacted": redacted,
                    "has_plaintext": has_plaintext,
                }
                break
            if not span.get("commitment"):
                leak_reason = f"redacted higher-TLP span {span_id!r} ({source_tlp}) is missing a SHA-256 commitment"
                leak_witness = {
                    "code": "TLP_LEAK_REFUSED",
                    "span_id": span_id,
                    "source_tlp": source_tlp,
                    "target_tlp": target_tlp,
                    "reason": "missing_commitment",
                }
                break
            redacted_higher += 1

    bundle_payload = tlp_doc.get("bundle_payload")
    if leak_witness is None and bundle_payload is not None:
        nested = _scan_payload_for_nested_leaks(bundle_payload, target_rank)
        if nested is not None:
            leak_reason = f"bundle_payload embeds unredacted {nested['source_tlp']} span {nested['span_id']!r} in {target_tlp} bundle"
            leak_witness = {**nested, "target_tlp": target_tlp}

    if leak_witness is None and bundle_payload is not None:
        serialized = bundle_payload if isinstance(bundle_payload, str) else canonical(bundle_payload).decode("utf-8")
        for fp in tlp_doc.get("sensitive_fingerprints") or ():
            source_tlp = normalize_tlp(fp["source_tlp"])
            if TLP_RANK[source_tlp] > target_rank:
                secret = fp.get("plaintext")
                if isinstance(secret, str) and secret and secret in serialized:
                    leak_reason = f"bundle_payload contains plaintext from {source_tlp} span {fp['span_id']!r} in {target_tlp} bundle"
                    leak_witness = {
                        "code": "TLP_LEAK_REFUSED",
                        "span_id": str(fp["span_id"]),
                        "source_tlp": source_tlp,
                        "target_tlp": target_tlp,
                        "reason": "plaintext_fingerprint_match",
                    }
                    break

    if leak_witness is None:
        claims.append(claim("tlp_monotonic_disclosure", PROVEN))
    else:
        claims.append(claim("tlp_monotonic_disclosure", REFUTED, f"TLP_LEAK_REFUSED: {leak_reason}"))
        failures.append(_Failure("tlp_monotonic_disclosure", "TLP_LEAK_REFUSED", leak_reason, leak_witness))

    summary = {
        "target_tlp": target_tlp,
        "bundle_mode": tlp_doc.get("bundle_mode", "redacted_attested"),
        "spans_checked": len(spans),
        "higher_tlp_redacted": redacted_higher,
    }
    return claims, failures, summary


def check(document: dict[str, Any]) -> Outcome:
    """Verify a validated ``logos.steganos-check-v1`` document in-process (called by sandbox child)."""
    kind = str(document["kind"])
    profile = str(document.get("profile", "production"))
    at = _parse_utc(document.get("verified_at"))
    trust_roots: Mapping[str, Any] = document.get("trust_roots") or {}

    claims: list[dict[str, Any]] = []
    failures: list[_Failure] = []
    result: dict[str, Any] = {"kind": kind, "profile": profile}

    if kind in ("tdx_quote", "sev_snp_quote") or (kind == "attested_bundle" and "tee_quote" in document):
        c, f, s = _check_tee_quote(kind, document["tee_quote"], trust_roots, profile, at)
        claims.extend(c)
        failures.extend(f)
        result["tee_quote"] = s

    if kind == "zktls_presentation" or (kind == "attested_bundle" and "zktls_presentation" in document):
        zktls_at = at if "verified_at" in document else _parse_utc(document["zktls_presentation"].get("session_timestamp"))
        c, f, s = _check_zktls(document["zktls_presentation"], trust_roots, profile, zktls_at)
        claims.extend(c)
        failures.extend(f)
        result["zktls_presentation"] = s

    if kind == "zk_proof_receipt" or (kind == "attested_bundle" and "zk_proof_receipt" in document):
        c, f, s = _check_zk_proof_receipt(document["zk_proof_receipt"], trust_roots, profile, at)
        claims.extend(c)
        failures.extend(f)
        result["zk_proof_receipt"] = s

    if "tlp_disclosure" in document:
        c, f, s = _check_tlp_disclosure(document["tlp_disclosure"])
        claims.extend(c)
        failures.extend(f)
        result["tlp_disclosure"] = s

    if not claims:
        raise LogosError("INVALID_DOCUMENT", f"no verifiable attestation payload for kind {kind!r}")

    statistics = {"claims_checked": len(claims), "claims_refuted": len(failures)}
    if failures:
        primary = min(failures, key=lambda item: _ERROR_PRIORITY.get(item.code, 99))
        counterexample = trace(
            document["name"],
            primary.claim_name,
            "witness",
            [(None, primary.witness)],
            source="logos-steganos",
            minimal=True,
        )
        return Outcome(
            REFUTED,
            bounds=None,
            claims=claims,
            counterexample=counterexample,
            error=(primary.code, primary.message),
            statistics=statistics,
            result=result,
        )

    return Outcome(PROVEN, bounds=None, claims=claims, statistics=statistics, result=result)


def _run(document: dict[str, Any], limits: Limits, files: dict[str, str] | None = None) -> dict[str, Any]:
    validate(document, STEGANOS)

    def go() -> Outcome:
        answer = process.run_python("logos.runners.steganos", document, limits, prefix="logos-steganos-")
        error = (str(answer["error"][0]), str(answer["error"][1])) if answer["error"] is not None else None
        return Outcome(
            answer["status"],
            bounds=answer["bounds"],
            claims=answer["claims"],
            counterexample=answer["counterexample"],
            error=error,
            statistics=answer["statistics"],
            result=answer["result"],
        )

    return issue(
        Subject(document["name"], "steganos", None if files else document, files or {}),
        Backend("logos-steganos", __version__, None, process.sandbox()),
        go,
    )


def run(document: dict[str, Any], limits: Limits = Limits()) -> dict[str, Any]:  # noqa: B008
    """Verify a ``logos.steganos-check-v1`` document inside the sandbox and emit a ``logos.receipt-v1``."""
    return _run(document, limits)


def run_file(path: Path, limits: Limits = Limits()) -> dict[str, Any]:  # noqa: B008
    document = load(path, STEGANOS)
    return _run(document, limits, {path.name: file_digest(path)})


def _child(_seconds: str, path: str) -> dict[str, Any]:
    try:
        document = json.loads(Path(path).read_text(encoding="utf-8"))
        outcome = check(document)
        return {
            "status": outcome.status,
            "bounds": outcome.bounds,
            "claims": list(outcome.claims),
            "counterexample": outcome.counterexample,
            "error": list(outcome.error) if outcome.error is not None else None,
            "statistics": outcome.statistics,
            "result": outcome.result,
        }
    except LogosError as error:
        return {"fatal": [error.code, str(error)]}
    except MemoryError:
        return {"fatal": ["MEMORY_LIMIT", "steganos: exceeded memory limit"]}


if __name__ == "__main__":
    print(json.dumps(_child(*sys.argv[1:])))
