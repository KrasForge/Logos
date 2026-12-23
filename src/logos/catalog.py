"""The proofs of this repository: what models/bindings.json lists, how each is run, and its last receipt."""

from __future__ import annotations

import os
from pathlib import Path
from typing import Any

from . import toolchain
from .contracts import BINDING, data, load


def root() -> Path:
    """The directory that holds models/."""
    return Path(os.environ.get("LOGOS_ROOT") or data("models").parent).resolve()


def bindings(base: Path | None = None) -> dict[str, Any]:
    return load((base or root()) / "models/bindings.json", BINDING)


def ready() -> dict[str, bool]:
    return {name: toolchain.available(name) for name in toolchain.lock()}
