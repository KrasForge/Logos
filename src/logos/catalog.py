"""The proofs of this repository: what models/bindings.json lists, how each is run, and its last receipt."""

from __future__ import annotations

import json
import os
from pathlib import Path
from typing import Any

from . import toolchain
from .contracts import BINDING, DATALOG, MODEL, OPT, LogosError, data, load
from .runners import datalog, optimize, statemachine, tla
from .runners.process import Limits


def root() -> Path:
    """The directory that holds models/."""
    return Path(os.environ.get("LOGOS_ROOT") or data("models").parent).resolve()


def bindings(base: Path | None = None) -> dict[str, Any]:
    return load((base or root()) / "models/bindings.json", BINDING)


def check_file(path: Path, *, limits: Limits | None = None, backend: str = "tlc", length: int = 10, cfg: Path | None = None) -> dict[str, Any]:
    """Run whatever fits the file."""
    if not path.is_file():
        raise LogosError("INVALID_DOCUMENT", f"there is no file {path}")
    given = {} if limits is None else {"limits": limits}
    if path.suffix == ".tla":
        return tla.run_apalache(path, cfg, length=length, **given) if backend == "apalache" else tla.run_tlc(path, cfg, **given)
    if path.suffix == ".json":
        try:
            return check_document(json.loads(path.read_text(encoding="utf-8")), backend=backend, length=length, limits=limits)
        except ValueError as error:
            raise LogosError("INVALID_DOCUMENT", f"{path}: {error}") from error
    raise LogosError("INVALID_DOCUMENT", f"no solver for {path.name}")


def check_document(document: Any, *, backend: str = "logos", length: int = 10, limits: Limits | None = None) -> dict[str, Any]:
    contract = document.get("contract") if isinstance(document, dict) else None
    given = {} if limits is None else {"limits": limits}
    if contract == MODEL:
        return tla.run_lowered(document, backend, length=length, **given) if backend in ("tlc", "apalache") else statemachine.run(document)
    if contract == DATALOG:
        return datalog.run(document, **given)
    if contract == OPT:
        return optimize.run(document, **given)
    raise LogosError("INVALID_DOCUMENT", f"{contract!r} is not something to check")


def ready() -> dict[str, bool]:
    return {name: toolchain.available(name) for name in toolchain.lock()}
