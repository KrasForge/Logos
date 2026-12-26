"""``logos.receipt-v1``: what was checked, by which solver, within which bounds, and what came out."""

from __future__ import annotations

import time
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from datetime import UTC, datetime
from typing import Any

from .contracts import RECEIPT, LogosError, digest, validate

PROVEN = "PROVEN_UNBOUNDED"
BOUNDED = "VERIFIED_BOUNDED"
OPTIMAL_SAT = "OPTIMAL_SAT"
REFUTED = "REFUTED"
UNSAT = "UNSAT"
VACUOUS_SPEC_ERROR = "VACUOUS_SPEC_ERROR"
UNSOUND_AXIOM_ERROR = "UNSOUND_AXIOM_ERROR"
UNKNOWN = "UNKNOWN_OR_TIMEOUT"
#: From best to worst: a receipt is as good as its worst claim.
ORDER = (PROVEN, BOUNDED, OPTIMAL_SAT, UNKNOWN, VACUOUS_SPEC_ERROR, UNSOUND_AXIOM_ERROR, UNSAT, REFUTED)
PASSING = frozenset({PROVEN, BOUNDED, OPTIMAL_SAT})

EXIT = {
    PROVEN: 0,
    BOUNDED: 0,
    OPTIMAL_SAT: 0,
    REFUTED: 1,
    UNSAT: 1,
    UNKNOWN: 3,
    VACUOUS_SPEC_ERROR: 3,
    UNSOUND_AXIOM_ERROR: 3,
}
EXIT_STALE = 2


@dataclass(frozen=True)
class Subject:
    id: str
    kind: str
    content: Any  # what the digest covers, besides the files
    files: Mapping[str, str] = field(default_factory=dict)

    def to_json(self) -> dict[str, Any]:
        return {"id": self.id, "kind": self.kind, "files": dict(self.files),
                "digest": digest({"content": self.content, "files": dict(self.files)})}


@dataclass(frozen=True)
class Backend:
    name: str
    version: str
    digest: str | None = None
    sandbox: str = "in-process"

    def to_json(self) -> dict[str, Any]:
        return {"name": self.name, "version": self.version, "digest": self.digest, "sandbox": self.sandbox}


@dataclass
class Outcome:
    """What a runner found. ``bounds`` is None only for a result that holds without any."""

    status: str
    bounds: dict[str, Any] | None = None
    claims: Sequence[dict[str, Any]] = ()
    counterexample: dict[str, Any] | None = None
    error: tuple[str, str] | None = None
    statistics: dict[str, Any] = field(default_factory=dict)
    result: Any = None
    witness: dict[str, Any] | None = None
    solver_digests: dict[str, str] | None = None
    input_sha256: str | None = None
    lean_axioms_used: list[str] | None = None
    cover_obligations_satisfied: int | bool | None = None
    bindings_sha256: str | None = None
    heavy_flock_wait_ms: int | float | None = None


def claim(name: str, status: str, detail: str = "") -> dict[str, Any]:
    return {"name": name, "status": status, **({"detail": detail} if detail else {})}


def worst(claims: Sequence[Mapping[str, Any]]) -> str:
    return max((c["status"] for c in claims), key=ORDER.index, default=UNKNOWN)


def issue(subject: Subject, backend: Backend, run: Callable[[], Outcome]) -> dict[str, Any]:
    """Run a check and write its receipt. A check that breaks off is unknown, never passed."""
    started = time.monotonic()
    try:
        found = run()
    except LogosError as error:
        found = Outcome(UNKNOWN, error=(error.code, str(error)))
    receipt: dict[str, Any] = {
        "contract": RECEIPT,
        "subject": subject.to_json(),
        "backend": backend.to_json(),
        "status": found.status,
        "bounds": found.bounds,
        "claims": list(found.claims),
        "statistics": found.statistics,
        "result": found.result,
        "counterexample": found.counterexample,
        "error": None if found.error is None else {"code": found.error[0], "message": found.error[1][:4000]},
        "issued_at": datetime.now(UTC).isoformat(timespec="seconds"),
        "duration_ms": int((time.monotonic() - started) * 1000),
    }
    if found.witness is not None:
        receipt["witness"] = found.witness
    if found.solver_digests is not None:
        receipt["solver_digests"] = dict(found.solver_digests)
    if found.input_sha256 is not None:
        receipt["input_sha256"] = found.input_sha256
    if found.lean_axioms_used is not None:
        receipt["lean_axioms_used"] = list(found.lean_axioms_used)
    if found.cover_obligations_satisfied is not None:
        receipt["cover_obligations_satisfied"] = found.cover_obligations_satisfied
    if found.bindings_sha256 is not None:
        receipt["bindings_sha256"] = found.bindings_sha256
    if found.heavy_flock_wait_ms is not None:
        receipt["heavy_flock_wait_ms"] = found.heavy_flock_wait_ms
    return validate({**receipt, "receipt_id": digest(receipt)}, RECEIPT)


def genuine(receipt: Mapping[str, Any]) -> bool:
    """Whether the receipt still has the content it was issued with. This is no signature."""
    return receipt.get("receipt_id") == digest({k: v for k, v in receipt.items() if k != "receipt_id"})
