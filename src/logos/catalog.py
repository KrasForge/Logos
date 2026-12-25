"""The proofs of this repository: what models/bindings.json lists, how each is run, and its last receipt."""

from __future__ import annotations

import json
import os
import threading
from collections.abc import Mapping
from pathlib import Path, PurePosixPath
from typing import Any

from . import drift, receipt, toolchain
from .contracts import BINDING, DATALOG, MODEL, OPT, RECEIPT, STEGANOS, LogosError, data, file_digest, load, validate
from .runners import datalog, lean, optimize, smt, statemachine, steganos, tla
from .runners.process import LONG, USUAL, Limits


def root() -> Path:
    """The directory that holds models/."""
    return Path(os.environ.get("LOGOS_ROOT") or data("models").parent).resolve()


def bindings(base: Path | None = None) -> dict[str, Any]:
    return load((base or root()) / "models/bindings.json", BINDING)


def _given(limits: Limits | None, memory_mb: int | None, seconds: float) -> dict[str, Limits]:
    """``memory_mb`` alone changes only the memory: the time stays what this kind of check usually gets."""
    if limits is None and memory_mb is not None:
        limits = Limits(seconds, memory_mb)
    return {} if limits is None else {"limits": limits}


def check_file(path: Path, *, limits: Limits | None = None, memory_mb: int | None = None, backend: str | None = None, length: int = 10,
               cfg: Path | None = None, upstream: Mapping[str, Path] | None = None) -> dict[str, Any]:
    """Run whatever fits the file. Without a ``backend``, TLC checks TLA+ and Logos itself a logos.model-v1."""
    if not path.is_file():
        raise LogosError("INVALID_DOCUMENT", f"there is no file {path}")
    usual, long = _given(limits, memory_mb, USUAL), _given(limits, memory_mb, LONG)
    if path.suffix == ".tla":
        return tla.run_apalache(path, cfg, length=length, **long) if backend == "apalache" else tla.run_tlc(path, cfg, **usual)
    if path.suffix == ".lean":
        return lean.run_file(path, **long)
    if path.suffix == ".smt2":
        return smt.run_file(path, **usual)
    if path.suffix == ".py":
        name = _upstream(path)
        if name not in (upstream or {}):
            raise LogosError("UPSTREAM_UNAVAILABLE", f"{path.name} reads files of {name}: give --upstream {name}=DIRECTORY")
        return smt.run_model(path, (upstream or {})[name], **long)
    if path.suffix == ".json":
        try:
            return check_document(json.loads(path.read_text(encoding="utf-8")), backend=backend or "logos", length=length, limits=limits, memory_mb=memory_mb)
        except ValueError as error:
            raise LogosError("INVALID_DOCUMENT", f"{path}: {error}") from error
    raise LogosError("INVALID_DOCUMENT", f"no solver for {path.name}")


def _upstream(path: Path) -> str:
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("UPSTREAM = "):
            return line.split('"')[1]
    raise LogosError("INVALID_DOCUMENT", f"{path.name} does not name its UPSTREAM")


def check_document(document: Any, *, backend: str = "logos", length: int = 10, limits: Limits | None = None,
                   memory_mb: int | None = None) -> dict[str, Any]:
    contract = document.get("contract") if isinstance(document, dict) else None
    given = _given(limits, memory_mb, USUAL)
    if contract == MODEL:
        return tla.run_lowered(document, backend, length=length, **given) if backend in ("tlc", "apalache") else statemachine.run(document, **given)
    if contract == DATALOG:
        return datalog.run(document, **given)
    if contract == OPT:
        return optimize.run(document, **given)
    if contract == STEGANOS:
        return steganos.run(document, **given)
    raise LogosError("INVALID_DOCUMENT", f"{contract!r} is not something to check")


class Catalog:
    """Runs a proof once per content, so that asking for its freshness is cheap."""

    def __init__(self, base: Path | None = None, upstream: Mapping[str, Path] | None = None, stored: Path | None = None) -> None:
        self.base = base or root()
        self.upstream = dict(upstream or {})
        self.bindings = bindings(self.base)
        self.by_id = {b["id"]: b for b in self.bindings["bindings"]}
        self._receipts: dict[tuple[str, str], dict[str, Any]] = {}
        self._locks = {name: threading.Lock() for name in self.by_id}
        for file in sorted(stored.glob("*.json")) if stored and stored.is_dir() else []:
            found = validate(json.loads(file.read_text(encoding="utf-8")), RECEIPT)
            if receipt.genuine(found) and found["subject"]["id"] in self.by_id:
                self._receipts[self._key(found["subject"]["id"])] = found

    def path(self, name: str) -> Path:
        if name not in self.by_id:
            raise LogosError("UNKNOWN_PROOF", f"there is no proof {name}; there are {', '.join(sorted(self.by_id))}")
        proof: str = next(p for p in self.by_id[name]["proof"] if PurePosixPath(p).suffix != ".cfg")
        return self.base / proof

    def _key(self, name: str) -> tuple[str, str]:
        self.path(name)
        return name, "".join(file_digest(self.base / p) for p in sorted(self.by_id[name]["proof"]))

    def receipt(self, name: str, limits: Limits | None = None) -> dict[str, Any]:
        key = self._key(name)
        with self._locks[name]:
            known = self._receipts.get(key)
            if known is None or known["subject"]["files"] != {PurePosixPath(p).name: file_digest(self.base / p) for p in self.by_id[name]["proof"]}:
                known = check_file(self.path(name), limits=limits, upstream=self.upstream)
                if known["error"] is None or known["error"]["code"] not in ("TIMEOUT", "TOOL_UNAVAILABLE"):
                    self._receipts[key] = known
            return known

    def freshness(self, look: drift.Upstream, names: list[str] | None = None, *, run: bool = True) -> dict[str, Any]:
        """For each proof: does it hold, and does it speak about the code as it is now? Both are needed."""
        for name in names or []:
            self.path(name)
        chosen = {"contract": BINDING, "bindings": [b for b in self.bindings["bindings"] if not names or b["id"] in names]}
        receipts = []
        for binding in chosen["bindings"] if run else []:
            try:
                receipts.append(self.receipt(binding["id"]))
            except LogosError as error:
                receipts.append(receipt.issue(receipt.Subject(binding["id"], "policy", binding["id"]), receipt.Backend("none", ""), _raise(error)))
        found = drift.report(chosen, self.base, look, receipts)
        by_id = {r["subject"]["id"]: r for r in receipts}
        proofs = []
        for entry in found["bindings"]:
            one, linked = by_id.get(entry["id"]), next((r for r in found["receipts"] if r["binding"] == entry["id"]), None)
            proofs.append({"id": entry["id"], "freshness": (linked or entry)["freshness"], "changed": entry["changed"], "unchecked": entry["unchecked"],
                           **({"status": one["status"], "bounds": one["bounds"], "receipt_id": one["receipt_id"],
                               "error": one["error"] and one["error"]["code"],
                               "counterexample": one["counterexample"] and one["counterexample"]["digest"]} if one else {})})
        promotable = run and bool(proofs) and all(p["freshness"] == drift.FRESH and p["status"] in receipt.PASSING for p in proofs)
        return {"freshness": found["freshness"], "promotable": promotable, "proofs": proofs}


def _raise(error: LogosError) -> Any:
    def run() -> receipt.Outcome:
        raise error
    return run


def ready() -> dict[str, bool]:
    return {name: toolchain.available(name) for name in toolchain.lock()}
