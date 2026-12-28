"""The tools. Each answers with a receipt; a long answer is put aside and named by its digest."""

from __future__ import annotations

import json
import re
import threading
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .. import (
    __version__,
    assurance,
    chora_bridge,
    drift,
    hw,
    kernel,
    laplace_bridge,
    life,
    lower,
    mev,
    modulo_custody,
    ops,
)
from ..catalog import Catalog, check_document
from ..contracts import DATALOG, MODEL, OPT, STEGANOS, LogosError, canonical, digest
from ..counterexample import export
from ..lower import mev_sizing
from ..receipt import BOUNDED, PASSING, Backend, Outcome, Subject, claim, issue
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
        for key in ("receipt_id", "status", "freshness", "promotable", "bounds", "pack_id", "wall_ms"):
            if key in found:
                short[key] = found[key]
        if found.get("error"):
            short["error"] = {"code": found["error"]["code"], "message": found["error"]["message"][:300]}
        if "claims" in found:
            bad = [c["name"][:120] for c in found["claims"] if c["status"] not in PASSING]
            short["claims"] = {"all": len(found["claims"]), "not_verified": len(bad), "first": bad[:3]}
        if "violations" in found and isinstance(found["violations"], list):
            short["violations"] = {"count": len(found["violations"]), "first": [v.get("rule_id") for v in found["violations"][:5]]}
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


def design_model_check(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return assurance.check_design_model(
        given["model"],
        require_target_reachable=given.get("require_target_reachable", True),
        require_non_tautological=given.get("require_non_tautological", True),
        require_properties=given.get("require_properties", True),
        limits=service.limits(given.get("seconds")),
    )


def mitigation_cutset_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return assurance.mitigation_cutset(
        given["attack_graph"],
        name=given.get("name"),
        exact_limit=given.get("exact_limit"),
        use_clingo=given.get("use_clingo", True),
        limits=service.limits(given.get("seconds")),
    )


def facts_taint_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return assurance.evaluate_facts_taint(
        given["facts"],
        name=given.get("name", "facts_taint_reachability"),
        rules=given.get("rules", assurance.DEFAULT_TAINT_RULES),
        outputs=given.get("outputs", assurance.taint.DEFAULT_OUTPUTS),
        run_souffle=given.get("run_souffle", True),
        fail_on_unguarded=given.get("fail_on_unguarded", False),
        limits=service.limits(given.get("seconds")),
    )


def tenant_rls_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return assurance.verify_tenant_rls_queries(
        given["queries"],
        name=given.get("name", "tenant_rls_queries"),
        owner_column=given.get("owner_column"),
        ctx_param=given.get("ctx_param"),
        limits=service.limits(given.get("seconds")),
    )


def guard_witness_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return assurance.synthesize_guard_witness(
        given["predicate_spec"],
        limits=service.limits(given.get("seconds")),
    )


def bounded_invariant_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return assurance.discharge_bounded_invariant(
        given["kernel_spec"],
        bound=given.get("bound"),
        limits=service.limits(given.get("seconds")),
    )


def monitor_placement_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return assurance.solve_monitor_placement(
        given["monitors"],
        given["budget"],
        name=given.get("name", "monitor_placement"),
        threat_weights=given.get("threat_weights"),
        allow_partial=given.get("allow_partial", False),
        use_clingo=given.get("use_clingo", True),
        limits=service.limits(given.get("seconds")),
    )


def match_longtail_mev_archetypes_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return mev.match_longtail_mev_archetypes(
        given["facts"],
        name=given.get("name", "longtail_mev_archetypes"),
        liquidity_floor=given.get("liquidity_floor"),
        run_souffle=given.get("run_souffle", True),
        require_souffle=given.get("require_souffle", False),
        limits=service.limits(given.get("seconds")),
    )


def solve_logos_envelope_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    cap_ms = int(service.limits(given.get("seconds")).seconds * 1000)
    timeout_ms = min(int(given.get("timeout_ms", 5000)), cap_ms)
    return mev.solve_logos_envelope(given["archetype_spec"], timeout_ms=timeout_ms)


def prove_alpha_spec_safety_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    cap_ms = int(service.limits(given.get("seconds")).seconds * 1000)
    timeout_ms = min(int(given.get("timeout_ms", 5000)), cap_ms)
    return mev.prove_alpha_spec_safety(
        given["alpha_spec"],
        allowed_targets=given.get("allowed_targets"),
        allowed_recipients=given.get("allowed_recipients"),
        allow_inventory_arb=given.get("allow_inventory_arb", False),
        timeout_ms=timeout_ms,
    )


def lower_mev_sizing_u256_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    cap_ms = int(service.limits(given.get("seconds")).seconds * 1000)
    timeout_ms = min(int(given.get("timeout_ms", 5000)), cap_ms)
    return mev_sizing.lower_mev_sizing_u256(given["sizing_spec"], timeout_ms=timeout_ms)


def check_hw_security_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return hw.evaluate_hw_security(
        given["facts"],
        name=given.get("name", "hw_security_audit"),
        min_trojan_fanin=given.get("min_trojan_fanin"),
        min_trojan_rare_bits=given.get("min_trojan_rare_bits"),
        run_souffle=given.get("run_souffle", True),
        require_souffle=given.get("require_souffle", False),
        fail_on_violation=given.get("fail_on_violation", True),
        limits=service.limits(given.get("seconds")),
    )


def solve_hw_switching_envelope_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    cap_ms = int(service.limits(given.get("seconds")).seconds * 1000)
    timeout_ms = min(int(given.get("timeout_ms", 5000)), cap_ms)
    return hw.solve_switching_envelope(given["rtl_spec"], timeout_ms=timeout_ms)


def verify_pcb_power_tree_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return hw.verify_power_tree(
        given["power_tree"],
        name=given.get("name", "pcb_power_tree"),
        use_clingo=given.get("use_clingo", True),
        limits=service.limits(given.get("seconds")),
    )


def diff_policy_reachability_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    cap_ms = int(service.limits(given.get("seconds")).seconds * 1000)
    timeout_ms = min(int(given.get("timeout_ms", 5000)), cap_ms)
    return ops.policy_reachability_diff(
        given["current_policy"],
        given["proposed_policy"],
        name=given.get("name", "oikos_policy_reachability_diff"),
        timeout_ms=timeout_ms,
    )


def plan_modulo_cycle_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return life.plan_cycle(
        given["cycle_spec"],
        name=given.get("name"),
        use_clingo=given.get("use_clingo", True),
        limits=service.limits(given.get("seconds")),
    )


def filter_career_vacancies_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return life.filter_vacancies(
        given["conditions"],
        given["vacancies"],
        conflicts=given["conflicts"],
        as_of=given["as_of"],
        applications=given.get("applications", ()),
        fx=given.get("fx"),
        limits=service.limits(given.get("seconds")),
    )


def check_modulo_custody_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return modulo_custody.check_modulo_custody(
        given["plugins"],
        name=given.get("name", "modulo_200_custody_audit"),
        adr_amendments=given.get("adr_amendments"),
        max_wasm_fuel=given.get("max_wasm_fuel", modulo_custody.DEFAULT_MAX_WASM_FUEL),
        run_souffle=given.get("run_souffle", True),
        require_souffle=given.get("require_souffle", False),
        fail_on_violation=given.get("fail_on_violation", True),
        limits=service.limits(given.get("seconds")),
    )


def check_chora_arch_firewall_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    kind = _one_of(given, "repo_path", "sources", "facts")
    source: Any = given[kind]
    return chora_bridge.check_chora_arch_firewall(
        source,
        name=given.get("name", "chora_arch_firewall"),
        core_rel=given.get("core_rel", "src/core"),
        shell_rel=given.get("shell_rel", "src/shell"),
        run_souffle=given.get("run_souffle", True),
        require_souffle=given.get("require_souffle", False),
        limits=service.limits(given.get("seconds")),
    )


def preflight_chora_falsify_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return chora_bridge.preflight_falsify_with_chora(
        given["model"],
        master_seed=int(given.get("master_seed", 20261225)),
        max_trajectories=int(given.get("max_trajectories", 256)),
        max_depth=given.get("max_depth"),
        budget_ms=float(given.get("budget_ms", 90.0)),
    )


def synthesize_chora_clamps_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    cap_ms = int(service.limits(given.get("seconds")).seconds * 1000)
    timeout_ms = min(int(given.get("timeout_ms", 5000)), cap_ms)
    return chora_bridge.synthesize_and_prove_clamps(
        given["model"],
        parameter_names=given.get("parameter_names"),
        master_seed=int(given.get("master_seed", 20261225)),
        max_depth=int(given.get("max_depth", 12)),
        max_k_induction=int(given.get("max_k_induction", 8)),
        timeout_ms=timeout_ms,
    )


def emit_chora_model_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    model = given["model"]
    mode = str(given.get("mode", "discrete_step"))
    master_seed = int(given.get("master_seed", 20261225))
    trajectories = int(given.get("trajectories", 256))
    include_rust = bool(given.get("include_rust_guards", True))

    def _run() -> Outcome:
        chora_doc = chora_bridge.emit_chora_model_v1(
            model,
            mode=mode,
            master_seed=master_seed,
            trajectories=trajectories,
        )
        rust_bundle = chora_bridge.emit_rust_guards(model) if include_rust else None
        return Outcome(
            BOUNDED,
            bounds={"mode": mode, "transitions": len(chora_doc["transitions"]), "invariants": len(chora_doc["invariants"])},
            claims=[claim("glossa_emit_chora_model_v1", BOUNDED)],
            statistics={"transitions": len(chora_doc["transitions"]), "invariants": len(chora_doc["invariants"])},
            result={
                "chora_model": chora_doc,
                "rust_guards": rust_bundle,
            },
        )

    model_name = str(model.get("name", "chora_emit")) if isinstance(model, dict) else "chora_emit"
    return issue(
        Subject(model_name, "model", model),
        Backend("logos-glossa-chora", __version__, None, "in-process"),
        _run,
    )


def check_arch_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return kernel.check_arch(
        str(given.get("pack_id", "pack-modulo-custody-v1")),
        given["facts"],
        use_aot=bool(given.get("use_aot", True)),
        limits=service.limits(given.get("seconds")),
    )


def check_lean_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    modules = given["modules"]
    main = str(given.get("main") or next(iter(modules), ""))
    return kernel.check_lean_proof(main, modules, limits=service.limits(given.get("seconds")))


def solve_highs_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    cap_ms = int(service.limits(given.get("seconds")).seconds * 1000)
    timeout_ms = min(int(given.get("timeout_ms", 5000)), cap_ms)
    return kernel.solve_linear_milp_qp(
        given["problem"],
        threads=given.get("threads"),
        timeout_ms=timeout_ms,
    )


def rank_inbox_blockers_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return kernel.rank_inbox_blockers(
        given["items"],
        name=str(given.get("name", "inbox_triage_blockers")),
        require_acyclic=bool(given.get("require_acyclic", True)),
    )


def check_normative_rules_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return kernel.check_normative_compliance(
        given["normative_spec"],
        name=given.get("name"),
    )


def run_hw_formal_lec_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return kernel.run_hw_formal_and_lec(
        given["hw_spec"],
        limits=service.limits(given.get("seconds")),
    )


def emit_rdl_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return lower.rdl.emit_rdl(given["rdl"])


def run_bitemporal_kg_rules_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return kernel.run_bitemporal_kg_rules(
        str(given["pack_id"]),
        given["facts"],
        name=given.get("name"),
    )


def verify_laplace_snapshot_store_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return laplace_bridge.verify_snapshot_store(
        snapshot_store_c=given.get("snapshot_store_c"),
        snapshot_store_path=given.get("snapshot_store_path"),
        ab_superblock_h=given.get("ab_superblock_h"),
        ab_superblock_path=given.get("ab_superblock_path"),
        barrier_enabled=given.get("barrier_enabled"),
        two_copies=given.get("two_copies"),
        clear_commits=given.get("clear_commits"),
        run_lean=bool(given.get("run_lean", True)),
        run_glossa=bool(given.get("run_glossa", True)),
        run_cbmc=bool(given.get("run_cbmc", True)),
        name=str(given.get("name", "SuperblockRecovery")),
        limits=service.limits(given.get("seconds")),
    )


def export_laplace_schedule_tool(service: Service, given: dict[str, Any]) -> dict[str, Any]:
    return laplace_bridge.export_laplace_schedule_receipt(
        given["witness"],
        master_seed=int(given.get("master_seed", laplace_bridge.DEFAULT_MASTER_SEED)),
        quantum_rbc=int(given.get("quantum_rbc", laplace_bridge.DEFAULT_QUANTUM_RBC)),
        virtual_clock_start_ns=int(
            given.get("virtual_clock_start_ns", laplace_bridge.DEFAULT_VIRTUAL_CLOCK_START_NS)
        ),
        x_scramble_mode=str(given.get("x_scramble_mode", laplace_bridge.DEFAULT_X_SCRAMBLE_MODE)),
    )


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
    Tool("check_design_model", PROVE,
         "Verify a lifecycle/design model (logos.model-v1) with strict vacuity detection, failing with VACUOUS_SPEC_ERROR on unreachable initial/target "
         "states, tautological self-loop-only transitions, empty properties, or deadlocks.",
         _object({"model": {"type": "object"}, "require_target_reachable": {"type": "boolean"}, "require_non_tautological": {"type": "boolean"},
                  "require_properties": {"type": "boolean"}, "seconds": SECONDS}, ("model",)), design_model_check),
    Tool("solve_mitigation_cutset", CHECK,
         "Compute a minimal chokepoint remediation set over a multi-language attack graph using Clingo with a deterministic exact hitting-set fallback.",
         _object({"attack_graph": {"type": "object"}, "name": {"type": "string", "minLength": 1, "maxLength": 100},
                  "exact_limit": {"type": "integer", "minimum": 0}, "use_clingo": {"type": "boolean"}, "seconds": SECONDS},
                 ("attack_graph",)), mitigation_cutset_tool),
    Tool("evaluate_facts_taint", CHECK,
         "Evaluate stratified Datalog taint and call-reachability queries over normalized fact tables (call_edges, dataflow_edges, entrypoints, "
         "external_sinks, authz_predicates) with Soufflé cross-check.",
         _object({"facts": {"type": "object"}, "name": {"type": "string", "minLength": 1, "maxLength": 100}, "rules": TEXT,
                  "outputs": {"type": "array", "minItems": 1, "items": {"type": "string", "minLength": 1}},
                  "run_souffle": {"type": "boolean"}, "fail_on_unguarded": {"type": "boolean"}, "seconds": SECONDS},
                 ("facts",)), facts_taint_tool),
    Tool("verify_tenant_rls", PROVE,
         "Prove with Z3 that every SQL/ORM repository query enforces tenant/owner isolation (tenant_id == ctx_tenant or owner_id == ctx_owner), "
         "refuting violating queries with a concrete cross-tenant counterexample.",
         _object({"queries": {"type": "array", "maxItems": 2000}, "name": {"type": "string", "minLength": 1, "maxLength": 100},
                  "owner_column": {"type": "string", "minLength": 1, "maxLength": 100},
                  "ctx_param": {"type": "string", "minLength": 1, "maxLength": 100}, "seconds": SECONDS},
                 ("queries",)), tenant_rls_tool),
    Tool("synthesize_guard_witness", PROVE,
         "Synthesize concrete seed values satisfying blocking branch, magic-header, and checksum/CRC guard predicates via Z3.",
         _object({"predicate_spec": {"type": "object"}, "seconds": SECONDS}, ("predicate_spec",)), guard_witness_tool),
    Tool("discharge_bounded_invariant", PROVE,
         "Run bounded Z3/SMT symbolic verification over a transition kernel to prove integer-overflow freedom, array-bounds safety, and state invariants.",
         _object({"kernel_spec": {"type": "object"}, "bound": {"type": "integer", "minimum": 1, "maximum": 200}, "seconds": SECONDS},
                 ("kernel_spec",)), bounded_invariant_tool),
    Tool("solve_monitor_placement", CHECK,
         "Select the highest-coverage subset of dry-run-verified monitors (tp == 100%, fp == 0) under explicit resource budgets using Clingo, "
         "refusing unverified monitors fail-closed and tagging estimated costs transparently.",
         _object({"monitors": {"type": "array", "maxItems": 2000, "items": {"type": "object"}},
                  "budget": {"oneOf": [{"type": "object"}, {"type": "number", "minimum": 0}]},
                  "name": {"type": "string", "minLength": 1, "maxLength": 100},
                  "threat_weights": {"type": "object", "additionalProperties": {"type": "integer", "minimum": 0}},
                  "allow_partial": {"type": "boolean"}, "use_clingo": {"type": "boolean"}, "seconds": SECONDS},
                 ("monitors", "budget")), monitor_placement_tool),
    Tool("match_longtail_mev_archetypes", CHECK,
         "Evaluate stratified Soufflé 2.5 pack-longtail-mev-v1.dl over basanos.facts-v1 to match long-tail MEV archetypes LT-01..LT-06 "
         "with transitive inherited-modifier guard resolution (excluding keeper-disguised cranks) and Python/Soufflé parity.",
         _object({"facts": {"type": "object"}, "name": {"type": "string", "minLength": 1, "maxLength": 100},
                  "liquidity_floor": {"type": "integer", "minimum": 0}, "run_souffle": {"type": "boolean"},
                  "require_souffle": {"type": "boolean"}, "seconds": SECONDS},
                 ("facts",)), match_longtail_mev_archetypes_tool),
    Tool("solve_logos_envelope", PROVE,
         "Solve Z3 fixed-point (uint256, WAD, RAY, Q64.96) feasibility envelope enforcing overflow guards, flash-loan callback solvency, "
         "and strictly positive net profit, emitting canonical logos.envelope-v1 bounds and witness.",
         _object({"archetype_spec": {"type": "object"},
                  "timeout_ms": {"type": "integer", "minimum": 50, "maximum": 60_000},
                  "seconds": SECONDS},
                 ("archetype_spec",)), solve_logos_envelope_tool),
    Tool("prove_alpha_spec_safety", PROVE,
         "Prove Stage 3 Z3 atomic safety post-conditions over mev.alpha_spec-v1.json: principal & profit monotonicity (min_net_profit_wei > 0), "
         "zero residual allowance & custody, and frozen calldata target/selector hardening with zero unauthorized transfer recipients.",
         _object({"alpha_spec": {"type": "object"},
                  "allowed_targets": {"type": "array", "items": {"type": "string"}},
                  "allowed_recipients": {"type": "array", "items": {"type": "string"}},
                  "allow_inventory_arb": {"type": "boolean"},
                  "timeout_ms": {"type": "integer", "minimum": 50, "maximum": 60_000},
                  "seconds": SECONDS},
                 ("alpha_spec",)), prove_alpha_spec_safety_tool),
    Tool("lower_mev_sizing_u256", PROVE,
         "Lower concave quadratic or 2-pool constant-product payoff expressions into overflow-checked Rust U256/U512 closed-form code "
         "(checked_mul/checked_div/isqrt) with Z3 overflow-freedom and equivalence verification.",
         _object({"sizing_spec": {"type": "object"},
                  "timeout_ms": {"type": "integer", "minimum": 50, "maximum": 60_000},
                  "seconds": SECONDS},
                 ("sizing_spec",)), lower_mev_sizing_u256_tool),
    Tool("check_hw_security", CHECK,
         "Evaluate stratified Soufflé 2.5 pack-hw-security-v1.dl over hw_rtl facts with live Soufflé parity, detecting unsynchronized CDC & "
         "async-reset glitches (SAB-HW-02), secret key-to-debug/JTAG/UART/MMIO taint, rare-trigger trojan cones, and missing lock bits (SAB-HW-04).",
         _object({"facts": {"type": "object"}, "name": {"type": "string", "minLength": 1, "maxLength": 100},
                  "min_trojan_fanin": {"type": "integer", "minimum": 1},
                  "min_trojan_rare_bits": {"type": "integer", "minimum": 1},
                  "run_souffle": {"type": "boolean"}, "require_souffle": {"type": "boolean"},
                  "fail_on_violation": {"type": "boolean"}, "seconds": SECONDS},
                 ("facts",)), check_hw_security_tool),
    Tool("solve_hw_switching_envelope", PROVE,
         "Compute Z3-verified worst-case RTL switching & burst envelope emitting canonical logos.envelope-v1 (max_burst_toggle_alpha, "
         "burst_duration_cycles, vdd_nominal_v, target_freq_mhz, peak_current_ma, envelope_digest) ready to seed chora-physics.template.json.",
         _object({"rtl_spec": {"type": "object"},
                  "timeout_ms": {"type": "integer", "minimum": 50, "maximum": 60_000},
                  "seconds": SECONDS},
                 ("rtl_spec",)), solve_hw_switching_envelope_tool),
    Tool("verify_pcb_power_tree", CHECK,
         "Verify PCB power-tree rail sequencing and inter-rail IO voltage compatibility (V_IH/V_IL/V_DD/overvoltage) via Clingo ASP "
         "with exact deterministic fallback, catching invalid sequences, dependency cycles, and unshifted 3.3V->1.8V crossings.",
         _object({"power_tree": {"type": "object"}, "name": {"type": "string", "minLength": 1, "maxLength": 100},
                  "use_clingo": {"type": "boolean"}, "seconds": SECONDS},
                 ("power_tree",)), verify_pcb_power_tree_tool),
    Tool("diff_policy_reachability", PROVE,
         "Compute Z3/Datalog reachability diff between current and proposed Oikos host/sandbox policies, proving net_none LAN/WAN isolation, "
         "engagement_airgap/pdk_nda_airgap/personal_vault mount non-interference, and cgroup slice memory <= physical RAM.",
         _object({"current_policy": {"type": "object"}, "proposed_policy": {"type": "object"},
                  "name": {"type": "string", "minLength": 1, "maxLength": 100},
                  "timeout_ms": {"type": "integer", "minimum": 50, "maximum": 60_000},
                  "seconds": SECONDS},
                 ("current_policy", "proposed_policy")), diff_policy_reachability_tool),
    Tool("plan_modulo_cycle", CHECK,
         "Solve /plan-cycle constraint schedules via Clingo ASP (with exact deterministic fallback), enforcing hard calendar commitments, "
         "project DAGs, circadian deep-work windows, sleep floors, and max_concurrent_epics <= 2; extracts minimal unsatisfiable core on UNSAT (SAB-LIFE-05).",
         _object({"cycle_spec": {"type": "object"}, "name": {"type": "string", "minLength": 1, "maxLength": 100},
                  "use_clingo": {"type": "boolean"}, "seconds": SECONDS},
                 ("cycle_spec",)), plan_modulo_cycle_tool),
    Tool("filter_career_vacancies", CHECK,
         "Say which vacancies meet the owner's hard conditions (places, permits, languages, salary floor, blocked employers, cooldown) and that their "
         "employer is no client under NDA. For local callers: `conditions` come from the personal vault and must not pass through a cloud model.",
         _object({"conditions": {"type": "object"}, "vacancies": {"type": "array", "minItems": 1, "maxItems": 5000, "items": {"type": "object"}},
                  "conflicts": {"type": "array", "maxItems": 5000, "items": {"type": "object"}}, "as_of": {"type": "string", "pattern": "^[0-9]{4}-[0-9]{2}-[0-9]{2}$"},
                  "applications": {"type": "array", "items": {"type": "object"}}, "fx": {"type": "object"}, "seconds": SECONDS},
                 ("conditions", "vacancies", "conflicts", "as_of")), filter_career_vacancies_tool),
    Tool("check_modulo_custody", CHECK,
         "Evaluate stratified Soufflé 2.5 pack-modulo-custody-v1.dl across Modulo plugin manifests enforcing all 4 ADR-0020 custody invariants: "
         "no direct pg/neo4j-driver/std::fs bypass (SAB-LIFE-03), stateless_projector zero SQL writes, WASM zero-ambient-authority, and Plugin #201 closure gate.",
         _object({"plugins": {"type": "array", "maxItems": 500, "items": {"type": "object"}},
                  "name": {"type": "string", "minLength": 1, "maxLength": 100},
                  "adr_amendments": {"type": "object", "additionalProperties": {"type": "string", "minLength": 1}},
                  "max_wasm_fuel": {"type": "integer", "minimum": 1},
                  "run_souffle": {"type": "boolean"}, "require_souffle": {"type": "boolean"},
                  "fail_on_violation": {"type": "boolean"}, "seconds": SECONDS},
                 ("plugins",)), check_modulo_custody_tool),
    Tool("check_chora_arch_firewall", CHECK,
         "Evaluate stratified Soufflé 2.5 arch_chora.dl (ADR-0017 / CHORA-230) over a C++17 source directory, inline file map, or EDB facts to enforce "
         "the pure-core zero-I/O/network/wall-clock/threading header firewall and strict FP compiler flags with live Soufflé/Python parity.",
         _object({"repo_path": {"type": "string", "minLength": 1, "maxLength": 4096},
                  "sources": {"type": "object", "additionalProperties": TEXT},
                  "facts": {"type": "object"},
                  "name": {"type": "string", "minLength": 1, "maxLength": 100},
                  "core_rel": {"type": "string", "minLength": 1, "maxLength": 200},
                  "shell_rel": {"type": "string", "minLength": 1, "maxLength": 200},
                  "run_souffle": {"type": "boolean"}, "require_souffle": {"type": "boolean"},
                  "seconds": SECONDS}), check_chora_arch_firewall_tool),
    Tool("preflight_chora_falsify", PROVE,
         "Lower a bounded logos.model-v1 into chora.model-v1 (mode: boundary_hunt) and run a deterministic <100ms boundary-hunt sweep; "
         "short-circuits heavy Apalache/TLC/Z3 solvers and returns REFUTED with chora.witness-v1 immediately on violation (ADR-0017 / LOGOS-218).",
         _object({"model": {"type": "object"},
                  "master_seed": {"type": "integer"},
                  "max_trajectories": {"type": "integer", "minimum": 1, "maximum": 10_000},
                  "max_depth": {"type": "integer", "minimum": 1, "maximum": 100},
                  "budget_ms": {"type": "number", "minimum": 5, "maximum": 5000},
                  "seconds": SECONDS},
                 ("model",)), preflight_chora_falsify_tool),
    Tool("synthesize_chora_clamps", PROVE,
         "Sweep and bisect the Chora numerical stability frontier over logos.model-v1 parameters to propose linear/interval clamps "
         "(e.g. lease_timeout_ms >= 3 * max_gc_pause_ms) and discharge them universally in real Z3 (ADR-0017 / LOGOS-218).",
         _object({"model": {"type": "object"},
                  "parameter_names": {"type": "array", "items": {"type": "string", "minLength": 1}},
                  "master_seed": {"type": "integer"},
                  "max_depth": {"type": "integer", "minimum": 1, "maximum": 100},
                  "max_k_induction": {"type": "integer", "minimum": 1, "maximum": 32},
                  "timeout_ms": {"type": "integer", "minimum": 50, "maximum": 60_000},
                  "seconds": SECONDS},
                 ("model",)), synthesize_chora_clamps_tool),
    Tool("emit_chora_model", CHECK,
         "Folded Glossa (logos emit --target chora): lower a logos.model-v1 spec into canonical chora.model-v1 transition guards and "
         "equivalent Rust guard functions so proof, code, and simulation never drift (ADR-0017 / LOGOS-218).",
         _object({"model": {"type": "object"},
                  "mode": {"enum": ["discrete_step", "boundary_hunt"]},
                  "master_seed": {"type": "integer"},
                  "trajectories": {"type": "integer", "minimum": 1, "maximum": 100_000},
                  "include_rust_guards": {"type": "boolean"},
                  "seconds": SECONDS},
                 ("model",)), emit_chora_model_tool),
    Tool("check_arch", CHECK,
         "Evaluate Plane 1 AOT Soufflé architectural firewall packs (pack-modulo-custody-v1, arch_aristoteles_v1, pack-hw-security-v1) "
         "in <150ms, returning canonical logos.arch_verdict-v1 (ADR-0021 / LOGOS-223).",
         _object({"pack_id": {"type": "string", "minLength": 1, "maxLength": 100},
                  "facts": {"type": "object"},
                  "use_aot": {"type": "boolean"},
                  "seconds": SECONDS},
                 ("facts",)), check_arch_tool),
    Tool("check_lean", PROVE,
         "Run Plane 4 Lean 4.36.0+ multi-kernel and standard-axiom gate permitting strictly {propext, Classical.choice, Quot.sound}; "
         "rejects sorry, custom axioms, and native_decide with UNSOUND_AXIOM_ERROR (ADR-0021 / LOGOS-224).",
         _object({"main": MODULE,
                  "modules": {"type": "object", "minProperties": 1, "maxProperties": 30, "propertyNames": MODULE, "additionalProperties": TEXT},
                  "seconds": SECONDS},
                 ("modules",)), check_lean_tool),
    Tool("solve_highs", CHECK,
         "Solve Plane 2 LP, MILP, or convex QP problems via HiGHS 1.16.1 (cgroup-pinned threads) with exact fallback, emitting OPTIMAL_SAT "
         "primal/dual solutions or UNSAT minimal core witness (ADR-0021 / LOGOS-227).",
         _object({"problem": {"type": "object"},
                  "threads": {"type": "integer", "minimum": 1, "maximum": 64},
                  "timeout_ms": {"type": "integer", "minimum": 50, "maximum": 60_000},
                  "seconds": SECONDS},
                 ("problem",)), solve_highs_tool),
    Tool("rank_inbox_blockers", CHECK,
         "Solve Plane 2 Clingo ASP /inbox-triage blocker dependency ranking (#043) with transitive unblock impact and cycle UNSAT core extraction (ADR-0021 / LOGOS-226).",
         _object({"items": {"type": "array", "minItems": 1, "maxItems": 2000, "items": {"type": "object"}},
                  "name": {"type": "string", "minLength": 1, "maxLength": 100},
                  "require_acyclic": {"type": "boolean"},
                  "seconds": SECONDS},
                 ("items",)), rank_inbox_blockers_tool),
    Tool("check_normative_rules", PROVE,
         "Lower ADR-008 normative_rule SPDX license matrices (#128) and regulatory control crosswalks (#129) into live Z3 5.5.0 checks (ADR-0021 / LOGOS-229).",
         _object({"normative_spec": {"type": "object"},
                  "name": {"type": "string", "minLength": 1, "maxLength": 100},
                  "seconds": SECONDS},
                 ("normative_spec",)), check_normative_rules_tool),
    Tool("run_hw_formal_lec", PROVE,
         "Run Plane 3 SymbiYosys + Bitwuzla SVA BMC/k-induction & eqy LEC with mandatory cover non-vacuity gate, emitting COI logos.witness-v1 and logos.envelope-v1 (ADR-0021 / LOGOS-233).",
         _object({"hw_spec": {"type": "object"},
                  "seconds": SECONDS},
                 ("hw_spec",)), run_hw_formal_lec_tool),
    Tool("emit_rdl", CHECK,
         "Folded Glossa (logos emit-rdl): lower SystemRDL / IP-XACT specs into matching SystemVerilog CSR + Rust PAC + C header stamped with systemrdl_sha256 (ADR-0021 / LOGOS-236).",
         _object({"rdl": {"oneOf": [{"type": "object"}, {"type": "string", "minLength": 1}]},
                  "seconds": SECONDS},
                 ("rdl",)), emit_rdl_tool),
    Tool("run_bitemporal_kg_rules", CHECK,
         "Evaluate Plane 1 stratified ADR-009 bitemporal KG Soufflé templates (ownership_rollup, bitemporal_conflict) returning cited assertion_id[] receipts (ADR-0021 / LOGOS-228).",
         _object({"pack_id": {"enum": ["ownership_rollup", "bitemporal_conflict"]},
                  "facts": {"type": "object"},
                  "name": {"type": "string", "minLength": 1, "maxLength": 100},
                  "seconds": SECONDS},
                 ("pack_id", "facts")), run_bitemporal_kg_rules_tool),
    Tool("verify_laplace_snapshot_store", PROVE,
         "Self-verify Laplace kernel/snapshot_store.c flush-barrier & superblock generation monotonicity invariants via CBMC harness, Z3 5.5.0 BV/induction proof, "
         "Lean 4.36.0+ standard-axiom check, and Folded Glossa Rust/C BFS conformance; refutes reverted flush barriers with logos.witness-v1 (ADR-0022 / LAPLACE-301, 315).",
         _object({"snapshot_store_c": TEXT,
                  "snapshot_store_path": {"type": "string", "minLength": 1, "maxLength": 4096},
                  "ab_superblock_h": TEXT,
                  "ab_superblock_path": {"type": "string", "minLength": 1, "maxLength": 4096},
                  "barrier_enabled": {"type": "boolean"},
                  "two_copies": {"type": "boolean"},
                  "clear_commits": {"type": "boolean"},
                  "run_lean": {"type": "boolean"},
                  "run_glossa": {"type": "boolean"},
                  "run_cbmc": {"type": "boolean"},
                  "name": {"type": "string", "minLength": 1, "maxLength": 100},
                  "seconds": SECONDS}), verify_laplace_snapshot_store_tool),
    Tool("export_laplace_schedule", CHECK,
         "Convert a normalized logos.witness-v1 (witness_kind: 'state_trace') directly into a schema-validated laplace.schedule-v1 deterministic fault/preemption schedule "
         "with zero manual translation; fails closed on non-state_trace witnesses (ADR-0022 / LAPLACE-302).",
         _object({"witness": {"type": "object"},
                  "master_seed": {"type": "integer", "minimum": 0},
                  "quantum_rbc": {"type": "integer", "minimum": 1},
                  "virtual_clock_start_ns": {"type": "integer", "minimum": 0},
                  "x_scramble_mode": {"enum": ["seeded_splitmix64", "alternating_0xAAAA5555", "disabled"]},
                  "seconds": SECONDS},
                 ("witness",)), export_laplace_schedule_tool),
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
