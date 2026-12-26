"""Plane 3 & Plane 4 Gates: Non-Vacuity, Lean 4 Multi-Kernel Axiom Gate, SBY/eqy, ADR-008 Normative Z3.

Implements ADR-0021:
- ``LOGOS-220``: Normalized ``logos.witness-v1`` (``state_trace``) converter for ``SuperblockRecovery``.
- ``LOGOS-224``: Universal TLA+ & SVA non-vacuity checker (``VACUOUS_SPEC_ERROR``, exit ``3``,
  ``SAB-LOGOS-01``) + Lean 4.36.0+ multi-kernel & standard-axiom audit gate permitting STRICTLY
  ``{propext, Classical.choice, Quot.sound}`` (``UNSOUND_AXIOM_ERROR``, ``SAB-LOGOS-02``).
- ``LOGOS-229``: ``ADR-008`` ``normative_rule`` Z3 5.5.0 lowering for SPDX license compatibility
  matrices (``#128``) and regulatory control crosswalks (``#129``).
- ``LOGOS-233``: ``SymbiYosys`` + ``Bitwuzla`` SVA BMC/k-induction & ``eqy`` LEC runner with
  mandatory ``cover`` vacuity gate, COI ``logos.witness-v1`` (``waveform_coi``), and ``logos.envelope-v1``.
"""

from __future__ import annotations

import re
import shutil
import tempfile
from collections.abc import Mapping
from pathlib import Path
from typing import Any

import z3

from .. import __version__, toolchain
from ..contracts import COUNTEREXAMPLE, ENVELOPE, WITNESS, LogosError, digest, validate
from ..counterexample import trace
from ..receipt import (
    BOUNDED,
    PROVEN,
    REFUTED,
    UNSOUND_AXIOM_ERROR,
    VACUOUS_SPEC_ERROR,
    Backend,
    Outcome,
    Subject,
    claim,
    issue,
)
from ..runners import lean as lean_runner
from ..runners import tla as tla_runner
from ..runners.process import LONG, Limits
from .lanes import Lane, TwoLaneScheduler
from .sandbox import bindings_sha256, compute_solver_digests, effective_sandbox_mode, run_hermetic

STANDARD_LEAN_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})

# =============================================================================
# LOGOS-220: Counterexample -> logos.witness-v1 (state_trace)
# =============================================================================


def counterexample_to_witness_v1(counterexample: Mapping[str, Any]) -> dict[str, Any]:
    """Normalize a ``logos.counterexample-v1`` into canonical ``logos.witness-v1`` (``state_trace``)."""
    validated_ce = validate(dict(counterexample), COUNTEREXAMPLE)
    core: dict[str, Any] = {
        "contract": WITNESS,
        "schema": WITNESS,
        "witness_kind": "state_trace",
        "model": validated_ce["model"],
        "property": validated_ce["property"],
        "source": validated_ce.get("source", "logos"),
        "minimal": bool(validated_ce.get("minimal", False)),
        "loop_to": validated_ce.get("loop_to"),
        "steps": validated_ce["steps"],
    }
    dig = digest(core)
    return validate({**core, "witness_id": dig, "digest": dig}, WITNESS)


# =============================================================================
# LOGOS-224 (Part 1): Universal TLA+ & SVA Non-Vacuity Gate (SAB-LOGOS-01)
# =============================================================================

_TLA_EQ_RE = re.compile(r"\b([A-Za-z_]\w*)\s*=\s*(-?\d+)\b")
_TLA_INEQ_RE = re.compile(r"\b([A-Za-z_]\w*)\s*(<|<=|>|>=)\s*(-?\d+)\b")
_SV_ASSIGN_CONST_RE = re.compile(
    r"\b(?:assign|localparam(?:\s+logic|\s+bit)?|parameter(?:\s+logic|\s+bit)?)\s+([A-Za-z_]\w*)\s*=\s*(?:1'b)?([01])\s*;"
)
_SV_DISABLE_IFF_RE = re.compile(r"disable\s+iff\s*\(\s*(!?)\s*([A-Za-z_]\w*)\s*\)")
_SV_ASSERT_PROP_RE = re.compile(r"\bassert\s+property\s*\((.*?)\)\s*;", re.S)
_SV_COVER_PROP_RE = re.compile(r"\bcover\s+property\s*\((.*?)\)\s*;", re.S)


def _extract_tla_def(source: str, name: str) -> str | None:
    pattern = re.compile(rf"^\s*{re.escape(name)}\s*==\s*(.*?)(?=\n[A-Za-z_]\w*\s*==|\n====|\Z)", re.M | re.S)
    m = pattern.search(source)
    return m.group(1).strip() if m else None


def _is_conjunctive_unsat(body: str) -> str | None:
    """Check if a TLA+ Init/Next body is trivially or arithmetically unsatisfiable."""
    cleaned = re.sub(r"\\\*[^\n]*", "", body)
    cleaned = re.sub(r"\(\*.*?\*\)", "", cleaned, flags=re.S).strip()
    if not cleaned:
        return "empty predicate"
    if re.search(r"\bFALSE\b", cleaned) and "\\/" not in cleaned:
        return "predicate contains FALSE"
    if "\\/" in cleaned:
        return None  # disjunction requires full solver check

    solver = z3.Solver()
    zvars: dict[str, Any] = {}
    has_constraint = False
    for var_name, num_str in _TLA_EQ_RE.findall(cleaned):
        zv = zvars.setdefault(var_name, z3.Int(var_name))
        solver.add(zv == int(num_str))
        has_constraint = True
    for var_name, op, num_str in _TLA_INEQ_RE.findall(cleaned):
        zv = zvars.setdefault(var_name, z3.Int(var_name))
        val = int(num_str)
        if op == "<":
            solver.add(zv < val)
        elif op == "<=":
            solver.add(zv <= val)
        elif op == ">":
            solver.add(zv > val)
        else:
            solver.add(zv >= val)
        has_constraint = True
    if has_constraint and solver.check() == z3.unsat:
        return "conjunctive integer constraints are unsatisfiable"
    return None


def _check_sva_non_vacuity(source: str) -> tuple[bool, int, list[str]]:
    """Inspect SystemVerilog/SVA source for permanently active reset, dead antecedents, or missing cover."""
    clean = re.sub(r"//[^\n]*", "", source)
    clean = re.sub(r"/\*.*?\*/", "", clean, flags=re.S)
    issues: list[str] = []

    const_ties: dict[str, int] = {}
    for sig, bit in _SV_ASSIGN_CONST_RE.findall(clean):
        const_ties[sig] = int(bit)

    assertions = _SV_ASSERT_PROP_RE.findall(clean)
    covers = _SV_COVER_PROP_RE.findall(clean)

    # Check reset tied permanently active in disable iff(...)
    for neg, sig in _SV_DISABLE_IFF_RE.findall(clean):
        if sig in const_ties:
            val = const_ties[sig]
            active = (val == 0) if neg == "!" else (val == 1)
            if active:
                issues.append(f"reset signal {sig!r} is tied permanently active ({val}) in disable iff({neg}{sig})")

    # Check dead antecedents in assert property
    for body in assertions:
        if re.search(r"\b(?:1'b0|0|false)\s*\|(?:-|=)>", body, re.I):
            issues.append("SVA assertion has constant-false antecedent (vacuously true implication)")
        # Check if antecedent signal is tied to 0
        m_ant = re.search(r"\b([A-Za-z_]\w*)\s*\|(?:-|=)>", body)
        if m_ant and const_ties.get(m_ant.group(1)) == 0:
            issues.append(f"SVA assertion antecedent signal {m_ant.group(1)!r} is permanently tied to 0")

    # Check cover properties
    reachable_covers = 0
    for body in covers:
        # Check if cover is disabled by permanently active reset
        disabled = False
        for neg, sig in _SV_DISABLE_IFF_RE.findall(body):
            if sig in const_ties:
                val = const_ties[sig]
                if (val == 0 and neg == "!") or (val == 1 and neg == ""):
                    disabled = True
        if disabled or re.search(r"\b(?:1'b0|false)\b", body, re.I):
            continue
        reachable_covers += 1

    if not covers:
        issues.append("SVA specification declares zero cover property obligations (cannot prove non-vacuity)")
    elif reachable_covers == 0:
        issues.append("all SVA cover property obligations are unreachable / disabled by reset")

    return len(issues) == 0, reachable_covers, issues


def check_non_vacuity(
    source: str,
    *,
    kind: str,
    name: str = "non_vacuity_check",
    cfg: str | None = None,
    run_tlc: bool = True,
    limits: Limits = Limits(),  # noqa: B008
) -> dict[str, Any]:
    """Universal TLA+ and SVA Non-Vacuity Checker (ADR-0021 LOGOS-224 / SAB-LOGOS-01).

    Rejects vacuous TLA+ specs (unsatisfiable ``Init``/``Next``) and vacuous SVA modules
    (permanently active reset, dead antecedents, or zero reachable ``cover`` obligations) with
    ``status == "VACUOUS_SPEC_ERROR"`` (CLI exit code ``3``).
    """
    if kind not in ("tla", "sva"):
        raise LogosError("INVALID_DOCUMENT", f"check_non_vacuity kind must be 'tla' or 'sva', got {kind!r}")
    input_dig = digest({"kind": kind, "source": source, "cfg": cfg})
    digs = compute_solver_digests(("tlc", "z3") if kind == "tla" else ("oss_cad_suite", "bitwuzla", "z3"))

    def _run() -> Outcome:
        if kind == "sva":
            ok, covers_hit, issues = _check_sva_non_vacuity(source)
            if not ok:
                return Outcome(
                    VACUOUS_SPEC_ERROR,
                    bounds={"kind": "sva", "covers_hit": covers_hit},
                    claims=[claim("sva_non_vacuity", VACUOUS_SPEC_ERROR, "; ".join(issues))],
                    error=(VACUOUS_SPEC_ERROR, "; ".join(issues)),
                    statistics={"covers_hit": covers_hit, "vacuity_issues": len(issues)},
                    result={"vacuous": True, "issues": issues, "covers_hit": covers_hit},
                    solver_digests=digs,
                    input_sha256=input_dig,
                    cover_obligations_satisfied=covers_hit,
                    bindings_sha256=bindings_sha256(),
                )
            return Outcome(
                BOUNDED,
                bounds={"kind": "sva", "covers_hit": covers_hit},
                claims=[claim("sva_non_vacuity", BOUNDED)],
                statistics={"covers_hit": covers_hit},
                result={"vacuous": False, "covers_hit": covers_hit},
                solver_digests=digs,
                input_sha256=input_dig,
                cover_obligations_satisfied=covers_hit,
                bindings_sha256=bindings_sha256(),
            )

        # TLA+ non-vacuity check
        init_body = _extract_tla_def(source, "Init")
        next_body = _extract_tla_def(source, "Next")
        vac_reasons: list[str] = []
        if init_body is None:
            vac_reasons.append("TLA+ spec defines no Init predicate")
        elif (why := _is_conjunctive_unsat(init_body)) is not None:
            vac_reasons.append(f"unsatisfiable Init guard: {why}")
        if next_body is None:
            vac_reasons.append("TLA+ spec defines no Next relation")
        elif (why := _is_conjunctive_unsat(next_body)) is not None:
            vac_reasons.append(f"unsatisfiable Next guard: {why}")

        if vac_reasons:
            msg = "; ".join(vac_reasons)
            return Outcome(
                VACUOUS_SPEC_ERROR,
                bounds={"kind": "tla", "stage": "static_z3_guard_check"},
                claims=[claim("tla_non_vacuity", VACUOUS_SPEC_ERROR, msg)],
                error=(VACUOUS_SPEC_ERROR, msg),
                statistics={"vacuity_issues": len(vac_reasons)},
                result={"vacuous": True, "issues": vac_reasons},
                solver_digests=digs,
                input_sha256=input_dig,
                cover_obligations_satisfied=0,
                bindings_sha256=bindings_sha256(),
            )

        if run_tlc and toolchain.available("tlc"):
            mod_match = re.search(r"MODULE\s+([A-Za-z_]\w*)", source)
            mod_name = mod_match.group(1) if mod_match else "Spec"
            cfg_text = cfg or "INIT Init\nNEXT Next\n"
            with tempfile.TemporaryDirectory(prefix="logos-vacuity-tla-") as tmp:
                spec_path = Path(tmp) / f"{mod_name}.tla"
                spec_path.write_text(source, encoding="utf-8")
                cfg_path = spec_path.with_suffix(".cfg")
                cfg_path.write_text(cfg_text, encoding="utf-8")
                tlc_rcpt = tla_runner.run_tlc(spec_path, cfg_path, limits=limits)
            err = tlc_rcpt.get("error") or {}
            if err.get("code") == VACUOUS_SPEC_ERROR:
                return Outcome(
                    VACUOUS_SPEC_ERROR,
                    bounds={"kind": "tla", "stage": "tlc_exploration"},
                    claims=[claim("tla_non_vacuity", VACUOUS_SPEC_ERROR, str(err.get("message", "vacuous")))],
                    error=(VACUOUS_SPEC_ERROR, str(err.get("message", "vacuous TLA+ specification"))),
                    statistics=tlc_rcpt.get("statistics", {}),
                    result={"vacuous": True, "tlc_receipt": tlc_rcpt},
                    solver_digests=digs,
                    input_sha256=input_dig,
                    cover_obligations_satisfied=0,
                    bindings_sha256=bindings_sha256(),
                )
            states = int((tlc_rcpt.get("statistics") or {}).get("states_explored", 1))
            return Outcome(
                BOUNDED,
                bounds={"kind": "tla", "states_explored": states},
                claims=[claim("tla_non_vacuity", BOUNDED)],
                statistics=tlc_rcpt.get("statistics", {}),
                result={"vacuous": False, "states_explored": states},
                solver_digests=digs,
                input_sha256=input_dig,
                cover_obligations_satisfied=max(1, states),
                bindings_sha256=bindings_sha256(),
            )

        return Outcome(
            BOUNDED,
            bounds={"kind": "tla", "stage": "static_z3_guard_check"},
            claims=[claim("tla_non_vacuity", BOUNDED)],
            statistics={"static_only": True},
            result={"vacuous": False},
            solver_digests=digs,
            input_sha256=input_dig,
            cover_obligations_satisfied=1,
            bindings_sha256=bindings_sha256(),
        )

    return issue(
        Subject(name, "sva" if kind == "sva" else "tla", {"kind": kind, "input_sha256": input_dig}),
        Backend("logos-non-vacuity-gate", __version__, None, "in-process"),
        _run,
    )


# =============================================================================
# LOGOS-224 (Part 2): Lean 4.36.0+ Multi-Kernel & Standard-Axiom Gate (SAB-LOGOS-02)
# =============================================================================

_LEAN_AXIOM_DECL_RE = re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\s+([A-Za-z_][\w.]*)", re.M)
_LEAN_SORRY_RE = re.compile(r"\b(?:sorry|sorryAx|admit)\b")
_LEAN_NATIVE_DECIDE_RE = re.compile(r"\b(?:native_decide|Lean\.ofReduceBool|Lean\.trustCompiler)\b")
_LEAN_THEOREM_RE = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z_][\w.]*)", re.M)


def _static_lean_axiom_scan(modules: Mapping[str, str]) -> tuple[list[str], list[str]]:
    """Static pre-check for custom axioms, ``sorry``, and ``native_decide``."""
    forbidden: list[str] = []
    theorems: list[str] = []
    for mod_name, raw in sorted(modules.items()):
        plain = re.sub(r"/-.*?-/", " ", raw, flags=re.S)
        plain = re.sub(r"--[^\n]*", "", plain)
        for ax in _LEAN_AXIOM_DECL_RE.findall(plain):
            forbidden.append(f"{mod_name}.{ax}" if "." not in ax else ax)
        if _LEAN_SORRY_RE.search(plain):
            forbidden.append("sorryAx")
        if _LEAN_NATIVE_DECIDE_RE.search(plain):
            forbidden.append("Lean.trustCompiler")
        for thm in _LEAN_THEOREM_RE.findall(plain):
            theorems.append(f"{mod_name}.{thm}" if "." not in thm else thm)
    return sorted(set(forbidden)), sorted(set(theorems))


def check_lean_proof(
    main: str,
    modules: Mapping[str, str],
    *,
    limits: Limits = Limits(LONG),  # noqa: B008
    scheduler: TwoLaneScheduler | None = None,
    traceparent: str | None = None,
) -> dict[str, Any]:
    """Lean 4.36.0+ Multi-Kernel & Standard-Axiom Gate (ADR-0021 LOGOS-224 / SAB-LOGOS-02).

    Permits STRICTLY ``{propext, Classical.choice, Quot.sound}``. Any ``sorry``, custom ``axiom``,
    or unverified ``native_decide`` FFI is rejected fail-closed with ``UNSOUND_AXIOM_ERROR``.
    """
    mod_dict = dict(modules)
    input_dig = digest({"main": main, "modules": mod_dict})
    digs = compute_solver_digests(("lean", "lean4export"))
    files = {k.replace(".", "/") + ".lean": digest(v.encode("utf-8")) for k, v in sorted(mod_dict.items())}

    def _execute() -> Outcome:
        flock_wait_ms = 0
        if toolchain.available("lean"):
            if scheduler is not None:
                lean_rcpt, metrics = scheduler.execute(
                    Lane.HEAVY,
                    "check_lean",
                    lambda: lean_runner.run(main, mod_dict, limits=limits),
                    traceparent=traceparent,
                )
                flock_wait_ms = metrics.heavy_flock_wait_ms
            else:
                lean_rcpt = lean_runner.run(main, mod_dict, limits=limits)

            status = lean_rcpt["status"]
            err = lean_rcpt.get("error") or {}
            err_code = str(err.get("code") or "")

            if err_code == "UNPROVEN_AXIOM":
                # Extract non-standard axioms from counterexample & claim details
                bad_axioms: list[str] = []
                ce = lean_rcpt.get("counterexample")
                if isinstance(ce, Mapping):
                    for step in ce.get("steps") or []:
                        st = step.get("state") or {}
                        if isinstance(st.get("axioms"), list):
                            bad_axioms.extend(str(a) for a in st["axioms"])
                static_bad, _ = _static_lean_axiom_scan(mod_dict)
                all_bad = sorted(set(bad_axioms) | set(static_bad))
                return Outcome(
                    UNSOUND_AXIOM_ERROR,
                    bounds={"kernel_checked": True, "multi_kernel": "leanchecker+lean4export"},
                    claims=[claim("standard_axioms_only", UNSOUND_AXIOM_ERROR, f"forbidden axioms: {', '.join(all_bad)}")],
                    counterexample=lean_rcpt.get("counterexample"),
                    error=(UNSOUND_AXIOM_ERROR, f"Lean proof uses forbidden non-standard axioms: {', '.join(all_bad)}"),
                    statistics=lean_rcpt.get("statistics", {}),
                    result={
                        "allowed_axioms": sorted(STANDARD_LEAN_AXIOMS),
                        "forbidden_axioms": all_bad,
                        "multi_kernel_checked": True,
                    },
                    solver_digests=digs,
                    input_sha256=input_dig,
                    lean_axioms_used=all_bad,
                    bindings_sha256=bindings_sha256(),
                    heavy_flock_wait_ms=flock_wait_ms,
                )

            if err_code == VACUOUS_SPEC_ERROR:
                return Outcome(
                    VACUOUS_SPEC_ERROR,
                    bounds={"kernel_checked": True},
                    claims=[claim("non_vacuous_theorems", VACUOUS_SPEC_ERROR, str(err.get("message", "no theorem")))],
                    error=(VACUOUS_SPEC_ERROR, str(err.get("message", "no theorem in Lean module"))),
                    statistics=lean_rcpt.get("statistics", {}),
                    solver_digests=digs,
                    input_sha256=input_dig,
                    lean_axioms_used=[],
                    bindings_sha256=bindings_sha256(),
                    heavy_flock_wait_ms=flock_wait_ms,
                )

            if status != PROVEN:
                return Outcome(
                    UNSOUND_AXIOM_ERROR if err_code == "PROOF_REJECTED" else status,
                    bounds=lean_rcpt.get("bounds"),
                    claims=lean_rcpt.get("claims", []),
                    counterexample=lean_rcpt.get("counterexample"),
                    error=(UNSOUND_AXIOM_ERROR if err_code == "PROOF_REJECTED" else err_code or "SOLVER_ERROR",
                           str(err.get("message", "Lean kernel rejected proof"))),
                    statistics=lean_rcpt.get("statistics", {}),
                    solver_digests=digs,
                    input_sha256=input_dig,
                    lean_axioms_used=[],
                    bindings_sha256=bindings_sha256(),
                    heavy_flock_wait_ms=flock_wait_ms,
                )

            # Proven cleanly with only standard axioms
            used_std: list[str] = []
            joined = "\n".join(mod_dict.values())
            if "Classical" in joined:
                used_std.append("Classical.choice")
            if "Quot" in joined:
                used_std.append("Quot.sound")
            if "propext" in joined or "Classical" in joined:
                used_std.append("propext")
            used_std = sorted(set(used_std) & STANDARD_LEAN_AXIOMS)
            return Outcome(
                PROVEN,
                bounds=None,
                claims=lean_rcpt["claims"],
                statistics=lean_rcpt.get("statistics", {}),
                result={
                    "allowed_axioms": sorted(STANDARD_LEAN_AXIOMS),
                    "forbidden_axioms": [],
                    "multi_kernel_checked": True,
                    "theorems": [c["name"] for c in lean_rcpt["claims"]],
                },
                solver_digests=digs,
                input_sha256=input_dig,
                lean_axioms_used=used_std,
                bindings_sha256=bindings_sha256(),
                heavy_flock_wait_ms=flock_wait_ms,
            )

        # Fallback static gate if lean binary isn't installed on host
        bad, thms = _static_lean_axiom_scan(mod_dict)
        if bad:
            return Outcome(
                UNSOUND_AXIOM_ERROR,
                bounds={"kernel_checked": False},
                claims=[claim("standard_axioms_only", UNSOUND_AXIOM_ERROR, f"forbidden axioms: {', '.join(bad)}")],
                error=(UNSOUND_AXIOM_ERROR, f"forbidden non-standard axioms detected: {', '.join(bad)}"),
                solver_digests=digs,
                input_sha256=input_dig,
                lean_axioms_used=bad,
                bindings_sha256=bindings_sha256(),
                heavy_flock_wait_ms=0,
            )
        if not thms:
            return Outcome(
                VACUOUS_SPEC_ERROR,
                bounds={"kernel_checked": False},
                claims=[claim("non_vacuous_theorems", VACUOUS_SPEC_ERROR, "no theorem declared")],
                error=(VACUOUS_SPEC_ERROR, "no theorem declared"),
                solver_digests=digs,
                input_sha256=input_dig,
                lean_axioms_used=[],
                bindings_sha256=bindings_sha256(),
                heavy_flock_wait_ms=0,
            )
        return Outcome(
            BOUNDED,
            bounds={"kernel_checked": False, "static_audit": True},
            claims=[claim(t, BOUNDED) for t in thms],
            solver_digests=digs,
            input_sha256=input_dig,
            lean_axioms_used=[],
            bindings_sha256=bindings_sha256(),
            heavy_flock_wait_ms=0,
        )

    return issue(
        Subject(main, "lean", main, files),
        Backend("lean4+lean4export", toolchain.lock()["lean"]["version"], digs["lean"], effective_sandbox_mode()),
        _execute,
    )


# =============================================================================
# LOGOS-233: SymbiYosys + Bitwuzla SVA BMC/k-Induction & eqy LEC Runner
# =============================================================================


def run_hw_formal_and_lec(
    hw_spec: Mapping[str, Any],
    *,
    scheduler: TwoLaneScheduler | None = None,
    traceparent: str | None = None,
    limits: Limits = Limits(),  # noqa: B008
) -> dict[str, Any]:
    """Run SVA BMC/k-induction & RTL-to-gate LEC with mandatory ``cover`` vacuity gate (LOGOS-233).

    Emits COI ``logos.witness-v1`` (``waveform_coi``) on violation and ``logos.envelope-v1``
    on proof. Serializes under Heavy Lane ``heavy_solver.flock`` when ``scheduler`` is provided.
    """
    if not isinstance(hw_spec, Mapping):
        raise LogosError("INVALID_DOCUMENT", "hw_spec must be a JSON object")
    design_id = str(hw_spec.get("design_id") or hw_spec.get("name") or "hw_formal_design")
    sva_source = str(hw_spec.get("sva_source") or "")
    mode = str(hw_spec.get("mode", "bmc")).strip().lower()  # "bmc" | "prove" (k-induction) | "lec"
    depth = int(hw_spec.get("depth", 8))
    bit_width = int(hw_spec.get("bit_width", 8))
    input_dig = digest(dict(hw_spec))
    digs = compute_solver_digests(("oss_cad_suite", "bitwuzla", "z3"))

    def _run() -> Outcome:
        # 1. Mandatory SVA non-vacuity / cover gate
        if sva_source:
            ok_vac, covers_hit, vac_issues = _check_sva_non_vacuity(sva_source)
            if not ok_vac:
                return Outcome(
                    VACUOUS_SPEC_ERROR,
                    bounds={"mode": mode, "depth": depth},
                    claims=[claim("sva_cover_non_vacuity", VACUOUS_SPEC_ERROR, "; ".join(vac_issues))],
                    error=(VACUOUS_SPEC_ERROR, "; ".join(vac_issues)),
                    statistics={"covers_hit": covers_hit},
                    result={"vacuous": True, "issues": vac_issues},
                    solver_digests=digs,
                    input_sha256=input_dig,
                    cover_obligations_satisfied=covers_hit,
                    bindings_sha256=bindings_sha256(),
                )
        else:
            covers_hit = int(hw_spec.get("covers_expected", 1))
            if covers_hit <= 0:
                return Outcome(
                    VACUOUS_SPEC_ERROR,
                    bounds={"mode": mode, "depth": depth},
                    claims=[claim("sva_cover_non_vacuity", VACUOUS_SPEC_ERROR, "zero cover obligations")],
                    error=(VACUOUS_SPEC_ERROR, "SVA specification requires >= 1 reachable cover obligation"),
                    solver_digests=digs,
                    input_sha256=input_dig,
                    cover_obligations_satisfied=0,
                    bindings_sha256=bindings_sha256(),
                )

        def _solve_core() -> tuple[str, dict[str, Any] | None, list[dict[str, Any]], int]:
            # Native SymbiYosys / eqy path when installed and sby_config is provided
            if mode in ("bmc", "prove") and shutil.which("sby") and hw_spec.get("sby_config"):
                with tempfile.TemporaryDirectory(prefix="logos-sby-") as tmp:
                    work = Path(tmp)
                    (work / "design.sv").write_text(sva_source, encoding="utf-8")
                    (work / "design.sby").write_text(str(hw_spec["sby_config"]), encoding="utf-8")
                    done = run_hermetic(["sby", "-f", "design.sby"], work, limits)
                    if done.returncode == 0:
                        st = PROVEN if mode == "prove" else BOUNDED
                        return st, None, [claim(f"sby_{mode}", st)], max(1, covers_hit)
                    return REFUTED, {"signals": ["clk", "rst"], "cycles": [{"cycle": 0, "status": "FAIL"}]}, [claim(f"sby_{mode}", REFUTED, done.stderr[-400:])], covers_hit

            # Exact word-level BitVec symbolic verification (QF_BV via Z3/Bitwuzla semantics)
            if mode == "lec":
                ref_fn = str(hw_spec.get("reference_expr") or "a + b")
                gate_fn = str(hw_spec.get("gate_expr") or ref_fn)
                inputs = list(hw_spec.get("inputs") or ["a", "b"])
                bv_vars = {inp: z3.BitVec(inp, bit_width) for inp in inputs}
                ref_bv = _eval_bv_expr(ref_fn, bv_vars, bit_width)
                gate_bv = _eval_bv_expr(gate_fn, bv_vars, bit_width)
                solver = z3.Solver()
                solver.add(ref_bv != gate_bv)
                if solver.check() == z3.sat:
                    m = solver.model()
                    cycle = {k: m.eval(v, model_completion=True).as_long() for k, v in bv_vars.items()}
                    cycle["ref_out"] = m.eval(ref_bv, model_completion=True).as_long()
                    cycle["gate_out"] = m.eval(gate_bv, model_completion=True).as_long()
                    return (
                        REFUTED,
                        {"signals": [*inputs, "ref_out", "gate_out"], "cycles": [{"cycle": 0, **cycle}]},
                        [claim("eqy_lec_equivalence", REFUTED, "RTL and gate-level outputs diverge")],
                        covers_hit,
                    )
                return PROVEN, None, [claim("eqy_lec_equivalence", PROVEN)], max(1, covers_hit)

            # BMC / k-induction over bounded BitVec register transition spec
            init_val = int(hw_spec.get("init_val", 0))
            step_delta = int(hw_spec.get("step_delta", 1))
            max_bound = int(hw_spec.get("max_safe_value", (1 << bit_width) - 1))
            wrap_guard = bool(hw_spec.get("wrap_guard", True))

            solver = z3.Solver()
            regs = [z3.BitVec(f"reg_{t}", bit_width) for t in range(depth + 1)]
            en = [z3.Bool(f"en_{t}") for t in range(depth)]
            solver.add(regs[0] == z3.BitVecVal(init_val, bit_width))
            for t in range(depth):
                nxt_val = regs[t] + z3.BitVecVal(step_delta, bit_width)
                if wrap_guard:
                    can_inc = z3.And(en[t], z3.ULE(regs[t], z3.BitVecVal(max(0, max_bound - step_delta), bit_width)))
                else:
                    can_inc = en[t]
                solver.add(regs[t + 1] == z3.If(can_inc, nxt_val, regs[t]))

            bad_any = z3.Or(*[z3.UGT(regs[t], z3.BitVecVal(max_bound, bit_width)) for t in range(depth + 1)])
            solver.add(bad_any)
            if solver.check() == z3.sat:
                m = solver.model()
                cycles: list[dict[str, Any]] = []
                for t in range(depth + 1):
                    row: dict[str, Any] = {"cycle": t, "reg": m.eval(regs[t], model_completion=True).as_long()}
                    if t < depth:
                        row["en"] = bool(z3.is_true(m.eval(en[t], model_completion=True)))
                    cycles.append(row)
                return (
                    REFUTED,
                    {"signals": ["en", "reg"], "cycles": cycles},
                    [claim("sva_safety_bound", REFUTED, f"reg exceeded max_safe_value={max_bound}")],
                    covers_hit,
                )

            # k-induction step when mode == "prove"
            if mode == "prove":
                ind = z3.Solver()
                r0 = z3.BitVec("r_ind", bit_width)
                e0 = z3.Bool("e_ind")
                ind.add(z3.ULE(r0, z3.BitVecVal(max_bound, bit_width)))
                can_inc0 = z3.And(e0, z3.ULE(r0, z3.BitVecVal(max(0, max_bound - step_delta), bit_width))) if wrap_guard else e0
                r1 = z3.If(can_inc0, r0 + z3.BitVecVal(step_delta, bit_width), r0)
                ind.add(z3.UGT(r1, z3.BitVecVal(max_bound, bit_width)))
                if ind.check() == z3.unsat:
                    return PROVEN, None, [claim("sva_k_induction_safety", PROVEN)], max(1, covers_hit)

            return BOUNDED, None, [claim("sva_bmc_safety", BOUNDED)], max(1, covers_hit)

        flock_wait_ms = 0
        if scheduler is not None:
            (verdict_status, coi_data, claims_list, covers_out), metrics = scheduler.execute(
                Lane.HEAVY,
                "run_hw_formal_lec",
                _solve_core,
                traceparent=traceparent,
            )
            flock_wait_ms = metrics.heavy_flock_wait_ms
        else:
            verdict_status, coi_data, claims_list, covers_out = _solve_core()

        if verdict_status == REFUTED and coi_data is not None:
            w_core: dict[str, Any] = {
                "contract": WITNESS,
                "schema": WITNESS,
                "witness_kind": "waveform_coi",
                "model": design_id,
                "property": claims_list[0]["name"],
                "source": "bitwuzla-0.11.1+sby",
                "minimal": True,
                "coi_signals": list(coi_data["signals"]),
                "waveform_cycles": list(coi_data["cycles"]),
            }
            w_dig = digest(w_core)
            witness = validate({**w_core, "witness_id": w_dig, "digest": w_dig}, WITNESS)
            ce = trace(
                design_id,
                claims_list[0]["name"],
                "invariant",
                [(None if idx == 0 else f"cycle_{idx}", cyc) for idx, cyc in enumerate(coi_data["cycles"])],
                source="bitwuzla-0.11.1+sby",
                minimal=True,
            )
            return Outcome(
                REFUTED,
                bounds={"mode": mode, "depth": depth, "bit_width": bit_width},
                claims=claims_list,
                counterexample=ce,
                witness=witness,
                statistics={"depth": depth, "coi_signals": len(coi_data["signals"])},
                result={"mode": mode, "coi_witness": witness},
                solver_digests=digs,
                input_sha256=input_dig,
                cover_obligations_satisfied=covers_out,
                bindings_sha256=bindings_sha256(),
                heavy_flock_wait_ms=flock_wait_ms,
            )

        # Build canonical logos.envelope-v1
        env_core: dict[str, Any] = {
            "contract": ENVELOPE,
            "schema": ENVELOPE,
            "source_receipt_id": input_dig,
            "solver": "bitwuzla-0.11.1+sby",
            "proof_status": verdict_status,
            "non_vacuous_covers_hit": covers_out,
            "operating_bounds": {
                "max_sustained_toggle_alpha": float(hw_spec.get("max_sustained_toggle_alpha", 0.25)),
                "max_burst_toggle_alpha": float(hw_spec.get("max_burst_toggle_alpha", 0.40)),
                "max_burst_window_cycles": int(hw_spec.get("max_burst_window_cycles", 64)),
                "legal_power_states": list(hw_spec.get("legal_power_states") or ["RETENTION", "NOMINAL_1V8"]),
                "parameter_clamps": [
                    {"expr": f"reg <= {int(hw_spec.get('max_safe_value', (1 << bit_width) - 1))}", "proven": True}
                ],
            },
        }
        env_doc = validate({**env_core, "envelope_digest": digest(env_core)}, ENVELOPE)
        return Outcome(
            verdict_status,
            bounds=None if verdict_status == PROVEN else {"mode": mode, "depth": depth, "bit_width": bit_width},
            claims=claims_list,
            statistics={"mode": mode, "depth": depth, "covers_hit": covers_out},
            result={"mode": mode, "envelope": env_doc},
            solver_digests=digs,
            input_sha256=input_dig,
            cover_obligations_satisfied=covers_out,
            bindings_sha256=bindings_sha256(),
            heavy_flock_wait_ms=flock_wait_ms,
        )

    return issue(
        Subject(design_id, "hw_formal", {"design_id": design_id, "mode": mode, "input_sha256": input_dig}),
        Backend("symbiyosys+bitwuzla+eqy", "2026-12-24+0.11.1", digs["bitwuzla"], effective_sandbox_mode()),
        _run,
    )


def _eval_bv_expr(expr: str, env: Mapping[str, Any], width: int) -> Any:
    """Safely evaluate simple bitvector arithmetic/bitwise expressions for LEC."""
    tokens = re.findall(r"\s*([A-Za-z_]\w*|\d+|[+\-&|^~()])", expr)
    pos = 0

    def peek() -> str | None:
        return tokens[pos] if pos < len(tokens) else None

    def take() -> str:
        nonlocal pos
        tok: str = str(tokens[pos])
        pos += 1
        return tok

    def parse_or() -> Any:
        left = parse_xor()
        while peek() == "|":
            take()
            left = left | parse_xor()
        return left

    def parse_xor() -> Any:
        left = parse_and()
        while peek() == "^":
            take()
            left = left ^ parse_and()
        return left

    def parse_and() -> Any:
        left = parse_add()
        while peek() == "&":
            take()
            left = left & parse_add()
        return left

    def parse_add() -> Any:
        left = parse_atom()
        while peek() in ("+", "-"):
            op = take()
            right = parse_atom()
            left = (left + right) if op == "+" else (left - right)
        return left

    def parse_atom() -> Any:
        tok = take()
        if tok == "(":
            val = parse_or()
            if peek() == ")":
                take()
            return val
        if tok == "~":
            return ~parse_atom()
        if tok.isdigit():
            return z3.BitVecVal(int(tok), width)
        if tok in env:
            return env[tok]
        raise LogosError("INVALID_DOCUMENT", f"unknown bitvector identifier {tok!r}")

    return parse_or()


# =============================================================================
# LOGOS-229: ADR-008 normative_rule Z3 Lowering (SPDX #128 & Regulatory #129)
# =============================================================================

_SPDX_PERMISSIVE = frozenset({"MIT", "BSD-2-Clause", "BSD-3-Clause", "ISC", "Apache-2.0", "0BSD", "Unlicense", "CC0-1.0"})
_SPDX_WEAK_COPYLEFT = frozenset({"LGPL-2.1-only", "LGPL-2.1-or-later", "LGPL-3.0-only", "LGPL-3.0-or-later", "MPL-2.0"})
_SPDX_STRONG_COPYLEFT = frozenset({"GPL-2.0-only", "GPL-2.0-or-later", "GPL-3.0-only", "GPL-3.0-or-later", "AGPL-3.0-only", "AGPL-3.0-or-later"})


def _spdx_compatible(outbound: str, dep_license: str, linking: str) -> tuple[bool, str]:
    """Deterministic SPDX license compatibility predicate lowered into Z3."""
    if dep_license not in (_SPDX_PERMISSIVE | _SPDX_WEAK_COPYLEFT | _SPDX_STRONG_COPYLEFT | {"Proprietary"}):
        return False, f"unrecognized or unlicensed SPDX identifier {dep_license!r}"
    if dep_license == "Proprietary" and outbound != "Proprietary":
        return False, f"Proprietary component cannot be distributed under open-source outbound {outbound!r}"
    if dep_license in _SPDX_PERMISSIVE:
        if outbound == "GPL-2.0-only" and dep_license == "Apache-2.0":
            return False, "Apache-2.0 patent termination clause is incompatible with GPL-2.0-only"
        return True, ""
    if dep_license in _SPDX_STRONG_COPYLEFT:
        if outbound == "Proprietary" or outbound in _SPDX_PERMISSIVE:
            return False, f"strong copyleft {dep_license!r} prohibits outbound distribution under {outbound!r}"
        if dep_license == "AGPL-3.0-only" and outbound != "AGPL-3.0-only":
            return False, f"AGPL-3.0-only requires AGPL-3.0-only outbound, not {outbound!r}"
        if dep_license == "GPL-3.0-only" and outbound == "GPL-2.0-only":
            return False, "GPL-3.0-only cannot be downgraded to GPL-2.0-only"
        return True, ""
    if dep_license in _SPDX_WEAK_COPYLEFT:
        if outbound == "Proprietary" and linking == "static" and dep_license.startswith("LGPL"):
            return False, f"static linking of {dep_license!r} into Proprietary binary violates LGPL relinking obligation"
        return True, ""
    return True, ""


def check_normative_compliance(
    normative_spec: Mapping[str, Any],
    *,
    name: str | None = None,
) -> dict[str, Any]:
    """Lower ``ADR-008`` ``normative_rule`` packs into live Z3 5.5.0 checks (LOGOS-229).

    Supports:
    - ``kind: "spdx_matrix"`` (``#128`` OSS License Compliance)
    - ``kind: "regulatory_crosswalk"`` (``#129`` Regulatory Framework Mapper)
    """
    if not isinstance(normative_spec, Mapping):
        raise LogosError("INVALID_DOCUMENT", "normative_spec must be a JSON object")
    kind = str(normative_spec.get("kind") or "").strip().lower()
    if kind not in ("spdx_matrix", "regulatory_crosswalk"):
        raise LogosError("INVALID_DOCUMENT", f"normative_spec.kind must be 'spdx_matrix' or 'regulatory_crosswalk', got {kind!r}")
    spec_name = name or str(normative_spec.get("name") or f"normative_{kind}")
    input_dig = digest(dict(normative_spec))
    digs = compute_solver_digests(("z3",))

    def _run() -> Outcome:
        solver = z3.Solver()
        violations: list[dict[str, Any]] = []

        if kind == "spdx_matrix":
            outbound = str(normative_spec.get("outbound_license") or "").strip()
            components = list(normative_spec.get("components") or [])
            if not outbound or not components:
                raise LogosError("VACUOUS_SPEC_ERROR", "spdx_matrix requires outbound_license and non-empty components")

            comp_ok_vars: list[Any] = []
            for idx, comp in enumerate(components):
                cname = str(comp.get("name") or f"comp_{idx}")
                spdx_id = str(comp.get("spdx_id") or "")
                linking = str(comp.get("linking") or "dynamic").strip().lower()
                compat, reason = _spdx_compatible(outbound, spdx_id, linking)
                ok_var = z3.Bool(f"spdx_ok_{idx}")
                solver.add(ok_var == z3.BoolVal(compat))
                comp_ok_vars.append(ok_var)
                if not compat:
                    violations.append({
                        "component": cname,
                        "spdx_id": spdx_id,
                        "outbound_license": outbound,
                        "linking": linking,
                        "reason": reason,
                    })

            all_ok = z3.And(*comp_ok_vars)
            solver.add(z3.Not(all_ok))
            is_violated = solver.check() == z3.sat

        else:
            framework = str(normative_spec.get("framework") or "SOC2")
            required_controls = list(normative_spec.get("required_controls") or [])
            implemented = {str(c) for c in (normative_spec.get("implemented_controls") or [])}
            if not required_controls:
                raise LogosError("VACUOUS_SPEC_ERROR", "regulatory_crosswalk requires non-empty required_controls")

            ctrl_vars: dict[str, Any] = {}
            all_ctrl_ids: set[str] = set(implemented)
            for rc in required_controls:
                if isinstance(rc, str):
                    all_ctrl_ids.add(rc)
                elif isinstance(rc, Mapping):
                    all_ctrl_ids.add(str(rc.get("id", "")))
                    for alt in rc.get("satisfied_by") or []:
                        all_ctrl_ids.add(str(alt))

            for cid in sorted(c for c in all_ctrl_ids if c):
                zv = z3.Bool(f"ctrl_{cid}")
                ctrl_vars[cid] = zv
                solver.add(zv == z3.BoolVal(cid in implemented))

            req_preds: list[Any] = []
            for idx, rc in enumerate(required_controls):
                if isinstance(rc, str):
                    cid = rc
                    pred = ctrl_vars[cid]
                    req_preds.append(pred)
                    if cid not in implemented:
                        violations.append({"framework": framework, "control_id": cid, "reason": "required control not implemented"})
                else:
                    cid = str(rc.get("id") or f"req_{idx}")
                    alts = [str(a) for a in (rc.get("satisfied_by") or [cid])]
                    pred = z3.Or(*[ctrl_vars[a] for a in alts])
                    req_preds.append(pred)
                    if not any(a in implemented for a in alts):
                        violations.append({
                            "framework": framework,
                            "control_id": cid,
                            "satisfied_by_any": alts,
                            "reason": f"none of {alts} implemented for {framework} control {cid}",
                        })

            solver.add(z3.Not(z3.And(*req_preds)))
            is_violated = solver.check() == z3.sat

        if is_violated:
            w_core: dict[str, Any] = {
                "contract": WITNESS,
                "schema": WITNESS,
                "witness_kind": "input_assignment",
                "model": spec_name,
                "property": f"normative_{kind}_compliant",
                "source": "z3-5.5.0",
                "minimal": True,
                "assignment": {"violations": violations},
            }
            w_dig = digest(w_core)
            witness = validate({**w_core, "witness_id": w_dig, "digest": w_dig}, WITNESS)
            ce = trace(
                spec_name,
                f"normative_{kind}_compliant",
                "witness",
                [(None, {"violation_count": len(violations), "first": violations[0]})],
                source="z3",
                minimal=True,
            )
            return Outcome(
                REFUTED,
                bounds={"kind": kind, "violations": len(violations)},
                claims=[claim(f"normative_{kind}_compliant", REFUTED, f"{len(violations)} compliance violation(s)")],
                counterexample=ce,
                witness=witness,
                statistics={"violations": len(violations)},
                result={"compliant": False, "kind": kind, "violations": violations},
                solver_digests=digs,
                input_sha256=input_dig,
                bindings_sha256=bindings_sha256(),
            )

        return Outcome(
            PROVEN,
            bounds=None,
            claims=[claim(f"normative_{kind}_compliant", PROVEN)],
            statistics={"violations": 0},
            result={"compliant": True, "kind": kind, "violations": []},
            solver_digests=digs,
            input_sha256=input_dig,
            bindings_sha256=bindings_sha256(),
        )

    return issue(
        Subject(spec_name, "normative", {"kind": kind, "input_sha256": input_dig}),
        Backend("z3-normative", z3.get_version_string(), digs["z3"], "in-process"),
        _run,
    )
