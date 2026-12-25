"""The tools. Each answers with a receipt; a long answer is put aside and named by its digest."""

from __future__ import annotations

import json
import re
import threading
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .. import drift
from ..catalog import Catalog, check_document
from ..contracts import DATALOG, MODEL, OPT, STEGANOS, LogosError, canonical, digest
from ..counterexample import export
from ..receipt import Backend, Subject, issue
from ..runners import lean, smt, tla
from ..runners.process import Limits
from .access import CHECK, PROVE

SPILL_BYTES = 2048
PAGE = 1500
MOST_KEPT = 1000


class Service:
    """What the tools share: the proofs of this repository, the answers put aside, and room for a few solvers."""

    def __init__(self, catalog: Catalog, spill: Path, *, solvers: int = 2, longest: float = 300, memory_mb: int = 2048) -> None:
        self.catalog, self.spill, self.longest, self.memory_mb = catalog, spill, longest, memory_mb
        self.room = threading.BoundedSemaphore(solvers)
        spill.mkdir(parents=True, exist_ok=True)

    def limits(self, seconds: float | None) -> Limits:
        return Limits(min(seconds or 60, self.longest), self.memory_mb)

    def keep(self, answer: dict[str, Any]) -> str:
        body = canonical(answer)
        name = digest(body)
        target = self.spill / f"{name.removeprefix('sha256:')}.json"
        if not target.exists():
            draft = target.with_suffix(f".{threading.get_ident()}")
            draft.write_bytes(body)
            draft.replace(target)
            kept = sorted(self.spill.glob("*.json"), key=lambda p: p.stat().st_mtime)
            for old in kept[:-MOST_KEPT]:
                old.unlink(missing_ok=True)
        return name

    def kept(self, name: str) -> dict[str, Any]:
        if not re.fullmatch(r"sha256:[0-9a-f]{64}", name):
            raise LogosError("INVALID_DOCUMENT", "a digest looks like sha256:<64 hexadecimal digits>")
        try:
            found: dict[str, Any] = json.loads((self.spill / f"{name.removeprefix('sha256:')}.json").read_text(encoding="utf-8"))
        except FileNotFoundError:
            raise LogosError("UNKNOWN_RESULT", "there is no such result here (any more); run the check again") from None
        return found

    def answer(self, found: dict[str, Any]) -> dict[str, Any]:
        """The receipt itself when it is short, else what matters most and where the rest is."""
        if len(canonical(found)) <= SPILL_BYTES:
            return found
        run = found.get("counterexample")
        short: dict[str, Any] = {"spilled": self.keep(found), "bytes": len(canonical(found))}
        for key in ("receipt_id", "status", "freshness", "promotable", "bounds"):
            if key in found:
                short[key] = found[key]
        if found.get("error"):
            short["error"] = {"code": found["error"]["code"], "message": found["error"]["message"][:300]}
        if "claims" in found:
            bad = [c["name"][:120] for c in found["claims"] if c["status"] not in ("PROVEN_UNBOUNDED", "VERIFIED_BOUNDED")]
            short["claims"] = {"all": len(found["claims"]), "not_verified": len(bad), "first": bad[:3]}
        if run:
            short["counterexample"] = {"digest": self.keep(run), "property": run["property"][:200], "kind": run["kind"], "minimal": run.get("minimal", False),
                                       "actions": [s["action"] for s in run["steps"][1:21]], "steps": len(run["steps"]) - 1}
        if "proofs" in found:
            short["proofs"] = [{k: p.get(k) for k in ("id", "status", "freshness", "receipt_id")} for p in found["proofs"][:8]]
        short["next"] = "read_result gives the rest"
        return short


@dataclass(frozen=True)
class Tool:
    name: str
    scope: str
    description: str
    schema: dict[str, Any]
    run: Callable[[Service, dict[str, Any]], dict[str, Any]]


def _object(properties: Mapping[str, Any], required: tuple[str, ...] = (), **more: Any) -> dict[str, Any]:
    return {"type": "object", "additionalProperties": False, "properties": dict(properties), "required": list(required), **more}


PROOF = {"type": "string", "maxLength": 100, "description": "a proof of this repository, as check_contract_drift lists them"}
SECONDS = {"type": "number", "minimum": 1, "maximum": 300, "description": "time limit; the default is 60"}
TEXT = {"type": "string", "maxLength": 400_000}
MODULE = {"type": "string", "pattern": "^[A-Za-z][A-Za-z0-9_]{0,60}$"}


def _one_of(given: dict[str, Any], *names: str) -> str:
    found = [n for n in names if n in given]
    if len(found) != 1:
        raise LogosError("INVALID_DOCUMENT", f"give exactly one of {', '.join(names)}")
    return found[0]


def _own(service: Service, name: str, suffix: str, seconds: float | None) -> dict[str, Any]:
    path = service.catalog.path(name)
    if path.suffix not in suffix.split():
        raise LogosError("INVALID_DOCUMENT", f"{name} is a {path.suffix} proof; another tool runs it")
    return service.catalog.receipt(name, None if seconds is None else service.limits(seconds))


def model_check(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    limits, kind = service.limits(given.get("seconds")), _one_of(given, "proof", "model", "tla")
    if kind == "proof":
        return _own(service, given["proof"], ".tla", given.get("seconds"))
    backend, length = given.get("backend"), given.get("length", 10)
    if kind == "model":
        return check_document(given["model"] if given["model"].get("contract") == MODEL else {}, backend=backend or "logos", length=length, limits=limits)
    if backend == "logos" or "cfg" not in given or "module" not in given:
        raise LogosError("INVALID_DOCUMENT", "TLA+ text needs its module name and cfg, and the backend tlc or apalache")
    import tempfile

    with tempfile.TemporaryDirectory(prefix="logos-spec-") as directory:
        spec = Path(directory) / f"{given['module']}.tla"
        spec.write_text(given["tla"], encoding="utf-8")
        spec.with_suffix(".cfg").write_text(given["cfg"], encoding="utf-8")
        return tla.run_apalache(spec, length=length, limits=limits) if backend == "apalache" else tla.run_tlc(spec, limits=limits)


def z3_check(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    if _one_of(given, "proof", "smt2") == "proof":
        return _own(service, given["proof"], ".py .smt2", given.get("seconds"))
    return smt.run(given.get("name", "smt"), given["smt2"], service.limits(given.get("seconds")))


def lean_proof(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    if _one_of(given, "proof", "modules") == "proof":
        return _own(service, given["proof"], ".lean", given.get("seconds"))
    return lean.run(given.get("main", next(iter(given["modules"]), "")), given["modules"], service.limits(given.get("seconds")), foreign=True)


def contract_drift(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return service.catalog.freshness(drift.observed(given.get("observed", {})), given.get("proofs"), run=given.get("run", True))


def _document(contract: str, key: str) -> Callable[[Service, dict[str, Any]], dict[str, Any]]:
    def run(service: Service, given: dict[str, Any]) -> dict[str, Any]:
        found = given[key]
        if found.get("contract") != contract:
            raise LogosError("INVALID_DOCUMENT", f"{key} has to be a {contract}")
        return check_document(found, limits=service.limits(given.get("seconds")))
    return run


def read_result(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    found = service.kept(given["digest"])
    if target := given.get("export"):
        text = export.export(found, target)
    else:
        text = json.dumps(found, indent=1, sort_keys=True, ensure_ascii=False)
    start = given.get("offset", 0)
    part = text[start : start + PAGE]
    after = start + len(part)
    return {"text": part, "offset": start, "length": len(text), "next": after if after < len(text) else None}


TOOLS = {tool.name: tool for tool in (
    Tool("run_model_check", PROVE,
         "Check a state machine: every reachable state is explored, and a violated property comes with a shortest run that violates it. "
         "Give a logos.model-v1 as `model`, TLA+ text with its `cfg` and `module` name, or the name of a stored `proof`.",
         _object({"proof": PROOF, "model": {"type": "object"}, "tla": TEXT, "cfg": TEXT, "module": MODULE, "backend": {"enum": ["logos", "tlc", "apalache"]},
                  "length": {"type": "integer", "minimum": 1, "maximum": 50, "description": "Apalache: longest run"}, "seconds": SECONDS}), model_check),
    Tool("run_z3_check", PROVE,
         "Decide SMT-LIB 2 text. Assert the system, and define a Boolean constant `violation...` for each thing that must not happen "
         "and `probe...` for each that must be possible. Or give the name of a stored `proof`.",
         _object({"proof": PROOF, "smt2": TEXT, "name": {"type": "string", "minLength": 1, "maxLength": 100}, "seconds": SECONDS}), z3_check),
    Tool("run_lean_proof", PROVE,
         "Build Lean 4 modules, check them again independently and list every axiom they rest on. sorry and axioms of one's own are refused. "
         "Pre-built Mathlib caches are supported when bundled or configured via LOGOS_MATHLIB. Give `modules` (name -> text) and `main`, or the name of a stored `proof`.",
         _object({"proof": PROOF, "main": MODULE, "modules": {"type": "object", "minProperties": 1, "maxProperties": 30, "propertyNames": MODULE, "additionalProperties": TEXT},
                  "seconds": SECONDS}), lean_proof),
    Tool("verify_datalog_equivalence", CHECK,
         "Evaluate Datalog rules (logos.datalog-check-v1) and compare the result with the expected one, with Soufflé and with what other engines derived.",
         _object({"check": {"type": "object"}, "seconds": SECONDS}, ("check",)), _document(DATALOG, "check")),
    Tool("solve_cutset_or_frontier", CHECK,
         "Solve a logos.opt-problem-v1: the smallest set that cuts every path, the best selection within a budget, or the Pareto frontier.",
         _object({"problem": {"type": "object"}, "seconds": SECONDS}, ("problem",)), _document(OPT, "problem")),
    Tool("verify_steganos_attestation", CHECK,
         "Verify hardware TEE attestation quotes, external ZK proof or zkTLS presentations, and monotonic TLP selective disclosure "
         "(logos.steganos-check-v1) inside the sandbox.",
         _object({"check": {"type": "object"}, "seconds": SECONDS}, ("check",)), _document(STEGANOS, "check")),
    Tool("check_contract_drift", CHECK,
         "Say for stored proofs whether they hold and still speak about the code as it is. `observed` holds the digests of the files as the caller "
         "sees them: repository -> path -> sha256:... . A file nobody has looked at makes a proof UNCHECKED, not FRESH.",
         _object({"proofs": {"type": "array", "maxItems": 50, "items": PROOF},
                  "observed": {"type": "object", "additionalProperties": {"type": "object", "maxProperties": 10_000, "additionalProperties": {"type": "string", "pattern": "^(sha256:[0-9a-f]{64})?$"}}},
                  "run": {"type": "boolean", "description": "false: compare the files only, without the results of the proofs"}}), contract_drift),
    Tool("read_result", CHECK,
         "Read a result that was too long, by its digest, page by page. With `export`, a counterexample is turned into a pytest module, a fault "
         "transcript for Laplace, a scaffold for audit-core, or readable text.",
         _object({"digest": {"type": "string"}, "offset": {"type": "integer", "minimum": 0}, "export": {"enum": sorted(export.FORMATS)}}, ("digest",)), read_result),
)}


def call(service: Service, tool: Tool, given: dict[str, Any]) -> dict[str, Any]:
    if tool.name == "read_result":
        return tool.run(service, given)
    with service.room:
        try:
            return service.answer(tool.run(service, given))
        except LogosError as error:  # a check that cannot be made is an answer too: unknown, never passed
            problem = error

            def fail() -> Any:
                raise problem

            return service.answer(issue(Subject(tool.name, "model", None), Backend("none", ""), fail))
