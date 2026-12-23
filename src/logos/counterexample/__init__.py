"""``logos.counterexample-v1``: one run that breaks a property, the same from every backend."""

from __future__ import annotations

from collections.abc import Sequence
from typing import Any

from ..contracts import COUNTEREXAMPLE, digest, validate


def trace(model: str, prop: str, kind: str, steps: Sequence[tuple[str | None, dict[str, Any]]], *,
          source: str, minimal: bool = False, loop_to: int | None = None) -> dict[str, Any]:
    body: dict[str, Any] = {
        "contract": COUNTEREXAMPLE, "model": model, "property": prop, "kind": kind, "source": source,
        "minimal": minimal, "loop_to": loop_to,
        "steps": [{"index": n, "action": action, "state": state} for n, (action, state) in enumerate(steps)],
    }
    return validate({**body, "digest": identity(body)}, COUNTEREXAMPLE)


def identity(body: dict[str, Any]) -> str:
    """The digest covers the run, not who found it, so two backends that find the same run agree."""
    return digest({k: v for k, v in body.items() if k not in ("digest", "source", "minimal")})
