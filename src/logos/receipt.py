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
REFUTED = "REFUTED"
UNKNOWN = "UNKNOWN_OR_TIMEOUT"
#: From best to worst: a receipt is as good as its worst claim.
ORDER = (PROVEN, BOUNDED, UNKNOWN, REFUTED)
PASSING = frozenset({PROVEN, BOUNDED})

EXIT = {PROVEN: 0, BOUNDED: 0, REFUTED: 1, UNKNOWN: 3}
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
    return validate({**receipt, "receipt_id": digest(receipt)}, RECEIPT)


def genuine(receipt: Mapping[str, Any]) -> bool:
    """Whether the receipt still has the content it was issued with. This is no signature."""
    return receipt.get("receipt_id") == digest({k: v for k, v in receipt.items() if k != "receipt_id"})
