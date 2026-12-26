"""The JSON contracts: validation, canonical bytes and digests."""

from __future__ import annotations

import hashlib
import json
from functools import cache
from pathlib import Path
from typing import Any

import jsonschema
from referencing import Registry, Resource

MODEL = "logos.model-v1"
DATALOG = "logos.datalog-check-v1"
OPT = "logos.opt-problem-v1"
STEGANOS = "logos.steganos-check-v1"
RECEIPT = "logos.receipt-v1"
COUNTEREXAMPLE = "logos.counterexample-v1"
BINDING = "logos.binding-v1"
ARCH_VERDICT = "logos.arch_verdict-v1"
WITNESS = "logos.witness-v1"
ENVELOPE = "logos.envelope-v1"
ALL = (MODEL, DATALOG, OPT, STEGANOS, RECEIPT, COUNTEREXAMPLE, BINDING, ARCH_VERDICT, WITNESS, ENVELOPE)


class LogosError(Exception):
    """A check that could not be done. ``code`` is part of the interface; ``REFUTED`` is never an error."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        super().__init__(message)


def data(name: str) -> Path:
    """A file of the repository, or the copy of it in the installed package."""
    packaged = Path(__file__).parent / "_data" / name
    return packaged if packaged.exists() else Path(__file__).parents[2] / name


@cache
def _validator(contract: str) -> Any:
    schemas = {name: json.loads((data("schemas") / f"{name}.json").read_text(encoding="utf-8")) for name in ALL}
    registry: Any = Registry().with_resources((s["$id"], Resource.from_contents(s)) for s in schemas.values())
    return jsonschema.Draft202012Validator(schemas[contract], registry=registry)


def validate(document: Any, contract: str) -> dict[str, Any]:
    error = jsonschema.exceptions.best_match(_validator(contract).iter_errors(document))
    if error is not None:
        where = "/".join(map(str, error.absolute_path)) or "the document"
        raise LogosError("INVALID_DOCUMENT", f"not a {contract}: {where}: {error.message[:400]}")
    found: dict[str, Any] = document
    return found


def load(path: Path, contract: str) -> dict[str, Any]:
    try:
        document = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        raise LogosError("INVALID_DOCUMENT", f"{path}: {error}") from error
    return validate(document, contract)


def canonical(value: Any) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False).encode()


def digest(value: Any) -> str:
    return "sha256:" + hashlib.sha256(value if isinstance(value, bytes) else canonical(value)).hexdigest()


def file_digest(path: Path) -> str:
    with open(path, "rb") as stream:
        return "sha256:" + hashlib.file_digest(stream, "sha256").hexdigest()
