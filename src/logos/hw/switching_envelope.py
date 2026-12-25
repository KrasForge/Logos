"""Z3-backed worst-case RTL switching & burst envelope calculator (ADR-0018, MORPHE-110).

Solves the exact worst-case simultaneous RTL block activation polytope under FSM mutual-exclusion,
implication, and concurrency constraints using Z3 exact integer optimization, then proves via Z3
UNSAT check that no legal state exceeds the reported peak switching activity. Emits canonical
``logos.envelope-v1`` fields ready to seed ``chora-physics.template.json``.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any

import z3

from ..contracts import LogosError, digest
from ..counterexample import trace
from ..receipt import BOUNDED, REFUTED, UNKNOWN, Backend, Outcome, Subject, claim, issue, worst

HW_ENVELOPE_SCHEMA = "logos.envelope-v1"
CHORA_PHYSICS_TEMPLATE = "chora-physics.template.json"
_SCALE = 1_000_000  # micro-scaling for exact integer Z3 optimization


@dataclass(frozen=True)
class _RtlBlock:
    id: str
    capacitance_pf: float
    active_alpha: float
    idle_alpha: float
    cap_micro: int
    active_c_alpha_micro: int
    idle_c_alpha_micro: int


def _req_positive_float(spec: Mapping[str, Any], key: str, *, allow_zero: bool = False) -> float:
    if key not in spec or spec[key] is None:
        raise LogosError("NEEDS_PARAMETERS", f"missing required physical parameter {key!r} (zero-guess contract)")
    raw = spec[key]
    if isinstance(raw, bool) or not isinstance(raw, (int, float)):
        raise LogosError("INVALID_DOCUMENT", f"parameter {key!r} must be a number")
    val = float(raw)
    if (allow_zero and val < 0.0) or (not allow_zero and val <= 0.0):
        op = ">=" if allow_zero else ">"
        raise LogosError("INVALID_DOCUMENT", f"parameter {key!r} must be {op} 0, got {val}")
    return val


def _req_positive_int(spec: Mapping[str, Any], key: str) -> int:
    if key not in spec or spec[key] is None:
        raise LogosError("NEEDS_PARAMETERS", f"missing required parameter {key!r} (zero-guess contract)")
    raw = spec[key]
    if isinstance(raw, bool) or not isinstance(raw, int) or raw <= 0:
        raise LogosError("INVALID_DOCUMENT", f"parameter {key!r} must be a positive integer")
    return raw


def _parse_alpha(val: Any, label: str) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise LogosError("INVALID_DOCUMENT", f"{label} must be a number in [0, 1]")
    f = float(val)
    if f < 0.0 or f > 1.0:
        raise LogosError("INVALID_DOCUMENT", f"{label} must be in [0, 1], got {f}")
    return f


def _parse_blocks(rtl_spec: Mapping[str, Any]) -> list[_RtlBlock]:
    raw_blocks = rtl_spec.get("blocks")
    if not isinstance(raw_blocks, list) or not raw_blocks:
        raise LogosError("NEEDS_PARAMETERS", "rtl_spec.blocks must be a non-empty list of RTL switching blocks")

    total_cap_opt = rtl_spec.get("total_capacitance_pf")
    total_cap_pf: float | None = None
    if total_cap_opt is not None:
        total_cap_pf = _req_positive_float(rtl_spec, "total_capacitance_pf")

    # Pre-check weights when per-block capacitance_pf is derived from total_capacitance_pf
    weights: list[float] = []
    for idx, entry in enumerate(raw_blocks):
        if not isinstance(entry, Mapping):
            raise LogosError("INVALID_DOCUMENT", f"blocks[{idx}] must be an object")
        w = entry.get("gate_count", entry.get("weight", 1))
        if isinstance(w, bool) or not isinstance(w, (int, float)) or float(w) <= 0.0:
            raise LogosError("INVALID_DOCUMENT", f"blocks[{idx}] gate_count/weight must be > 0")
        weights.append(float(w))
    total_weight = sum(weights)

    parsed: list[_RtlBlock] = []
    seen: set[str] = set()
    for idx, entry in enumerate(raw_blocks):
        bid = entry.get("id")
        if not isinstance(bid, str) or not bid:
            raise LogosError("INVALID_DOCUMENT", f"blocks[{idx}].id must be a non-empty string")
        if bid in seen:
            raise LogosError("INVALID_DOCUMENT", f"duplicate block id {bid!r}")
        seen.add(bid)

        if "capacitance_pf" in entry and entry["capacitance_pf"] is not None:
            cap_pf = _req_positive_float(entry, "capacitance_pf")
        elif total_cap_pf is not None:
            cap_pf = total_cap_pf * (weights[idx] / total_weight)
        else:
            raise LogosError(
                "NEEDS_PARAMETERS",
                f"blocks[{idx}] ({bid!r}) missing capacitance_pf and no total_capacitance_pf provided",
            )

        if "active_toggle_alpha" not in entry or entry["active_toggle_alpha"] is None:
            raise LogosError("NEEDS_PARAMETERS", f"blocks[{idx}] ({bid!r}) missing active_toggle_alpha")
        active_alpha = _parse_alpha(entry["active_toggle_alpha"], f"blocks[{idx}].active_toggle_alpha")
        idle_alpha = _parse_alpha(entry.get("idle_toggle_alpha", 0.0), f"blocks[{idx}].idle_toggle_alpha")
        if idle_alpha > active_alpha:
            raise LogosError("INVALID_DOCUMENT", f"blocks[{idx}] idle_toggle_alpha ({idle_alpha}) > active_toggle_alpha ({active_alpha})")

        cap_micro = max(1, round(cap_pf * _SCALE))
        active_ca = round(cap_pf * active_alpha * _SCALE)
        idle_ca = round(cap_pf * idle_alpha * _SCALE)
        parsed.append(
            _RtlBlock(
                id=bid,
                capacitance_pf=cap_pf,
                active_alpha=active_alpha,
                idle_alpha=idle_alpha,
                cap_micro=cap_micro,
                active_c_alpha_micro=active_ca,
                idle_c_alpha_micro=idle_ca,
            )
        )
    return parsed


def _add_fsm_constraints(
    target: z3.Optimize | z3.Solver,
    act: Mapping[str, Any],
    rtl_spec: Mapping[str, Any],
) -> None:
    """Encode RTL FSM mutual exclusions, implications, forced-on/off blocks, and concurrency caps."""
    mutex_groups = rtl_spec.get("mutex_groups") or []
    if not isinstance(mutex_groups, list):
        raise LogosError("INVALID_DOCUMENT", "mutex_groups must be a list of block-id lists")
    for idx, group in enumerate(mutex_groups):
        if not isinstance(group, list) or len(group) < 2:
            raise LogosError("INVALID_DOCUMENT", f"mutex_groups[{idx}] must list at least 2 block ids")
        for bid in group:
            if bid not in act:
                raise LogosError("INVALID_DOCUMENT", f"mutex_groups[{idx}] references unknown block {bid!r}")
        target.add(z3.AtMost(*[act[bid] for bid in group], 1))

    implications = rtl_spec.get("implications") or []
    if not isinstance(implications, list):
        raise LogosError("INVALID_DOCUMENT", "implications must be a list of [src_block, dst_block] pairs")
    for idx, pair in enumerate(implications):
        if not isinstance(pair, list) or len(pair) != 2 or pair[0] not in act or pair[1] not in act:
            raise LogosError("INVALID_DOCUMENT", f"implications[{idx}] must be [known_block, known_block]")
        target.add(z3.Implies(act[pair[0]], act[pair[1]]))

    forced_on = rtl_spec.get("always_active") or []
    if not isinstance(forced_on, list):
        raise LogosError("INVALID_DOCUMENT", "always_active must be a list of block ids")
    for bid in forced_on:
        if bid not in act:
            raise LogosError("INVALID_DOCUMENT", f"always_active references unknown block {bid!r}")
        target.add(act[bid])

    max_conc = rtl_spec.get("max_concurrent_active")
    if max_conc is not None:
        if isinstance(max_conc, bool) or not isinstance(max_conc, int) or max_conc < 0:
            raise LogosError("INVALID_DOCUMENT", "max_concurrent_active must be a non-negative integer")
        target.add(z3.AtMost(*list(act.values()), max_conc))


def solve_switching_envelope(
    rtl_spec: Mapping[str, Any],
    *,
    timeout_ms: int = 5000,
) -> dict[str, Any]:
    """Compute worst-case RTL switching/burst envelope via Z3 and emit canonical ``logos.envelope-v1``.

    Enforces the Domain IV zero-guess physical parameter contract (missing ``vdd_nominal_v``,
    ``target_freq_mhz``, ``burst_duration_cycles``, or block switching capacitances fail with
    ``NEEDS_PARAMETERS``). Proves optimality via a secondary Z3 UNSAT upper-bound check and seeds
    ``chora-physics.template.json``.
    """
    if not isinstance(rtl_spec, Mapping):
        raise LogosError("INVALID_DOCUMENT", "rtl_spec must be a JSON object")
    if isinstance(timeout_ms, bool) or not isinstance(timeout_ms, int) or timeout_ms < 50 or timeout_ms > 60_000:
        raise LogosError("INVALID_DOCUMENT", "timeout_ms must be an integer in 50..60000")

    name = str(rtl_spec.get("design_id") or rtl_spec.get("name") or "rtl_switching_envelope")

    def _run() -> Outcome:
        vdd_nominal_v = _req_positive_float(rtl_spec, "vdd_nominal_v")
        target_freq_mhz = _req_positive_float(rtl_spec, "target_freq_mhz")
        burst_duration_cycles = _req_positive_int(rtl_spec, "burst_duration_cycles")
        leakage_current_ma = _req_positive_float(rtl_spec, "leakage_current_ma", allow_zero=True) if "leakage_current_ma" in rtl_spec and rtl_spec["leakage_current_ma"] is not None else 0.0
        burst_surge_factor = _req_positive_float(rtl_spec, "burst_surge_factor") if "burst_surge_factor" in rtl_spec and rtl_spec["burst_surge_factor"] is not None else 1.0
        if burst_surge_factor < 1.0:
            raise LogosError("INVALID_DOCUMENT", "burst_surge_factor must be >= 1.0")
        max_allowable_current_ma: float | None = None
        if "max_allowable_current_ma" in rtl_spec and rtl_spec["max_allowable_current_ma"] is not None:
            max_allowable_current_ma = _req_positive_float(rtl_spec, "max_allowable_current_ma")

        clock_domain_name = str(rtl_spec.get("clock_domain") or "clk_core")
        blocks = _parse_blocks(rtl_spec)

        opt = z3.Optimize()
        opt.set("timeout", timeout_ms)
        act: dict[str, Any] = {blk.id: z3.Bool(f"act_{blk.id}") for blk in blocks}
        _add_fsm_constraints(opt, act, rtl_spec)

        base_idle_micro = sum(blk.idle_c_alpha_micro for blk in blocks)
        deltas = [(blk, blk.active_c_alpha_micro - blk.idle_c_alpha_micro) for blk in blocks]
        for blk, delta in deltas:
            if delta > 0:
                opt.add_soft(act[blk.id], weight=delta)

        verdict = opt.check()
        if verdict == z3.unknown:
            return Outcome(
                UNKNOWN,
                bounds={"timeout_ms": timeout_ms, "blocks": len(blocks)},
                claims=[claim("worst_case_switching_envelope", UNKNOWN, "z3 timed out solving RTL switching polytope")],
                error=("TIMEOUT", f"z3 timed out after {timeout_ms}ms"),
            )
        if verdict == z3.unsat:
            ce = trace(
                name,
                "fsm_constraints_satisfiable",
                "invariant",
                [(None, {"blocks": [b.id for b in blocks], "reason": "RTL FSM constraints are unsatisfiable"})],
                source="z3",
                minimal=True,
            )
            return Outcome(
                REFUTED,
                bounds={"timeout_ms": timeout_ms, "blocks": len(blocks)},
                claims=[claim("fsm_constraints_satisfiable", REFUTED, "contradictory RTL activation constraints")],
                counterexample=ce,
                result={"schema": HW_ENVELOPE_SCHEMA, "z3_status": "unsat"},
            )

        model = opt.model()
        active_blocks = [
            blk.id for blk in blocks if z3.is_true(model.eval(act[blk.id], model_completion=True))
        ]
        active_set = set(active_blocks)
        idle_blocks = [blk.id for blk in blocks if blk.id not in active_set]
        opt_gain_micro = sum(delta for blk, delta in deltas if blk.id in active_set)
        opt_eff_ca_micro = base_idle_micro + opt_gain_micro

        # Independent Z3 UNSAT proof that no legal state exceeds opt_eff_ca_micro
        verifier = z3.Solver()
        verifier.set("timeout", timeout_ms)
        v_act: dict[str, Any] = {blk.id: z3.Bool(f"v_act_{blk.id}") for blk in blocks}
        _add_fsm_constraints(verifier, v_act, rtl_spec)
        pos_terms = [(v_act[blk.id], delta) for blk, delta in deltas if delta > 0]
        if pos_terms:
            verifier.add(z3.PbGe(pos_terms, opt_gain_micro + 1))
            upper_bound_verdict = verifier.check()
            upper_bound_proven = upper_bound_verdict == z3.unsat
        else:
            upper_bound_proven = True

        total_cap_pf = sum(b.capacitance_pf for b in blocks)
        eff_switching_cap_pf = opt_eff_ca_micro / _SCALE
        max_burst_toggle_alpha = round(eff_switching_cap_pf / total_cap_pf, 6)
        # P_dyn [mW] = C_eff [pF] * Vdd^2 [V^2] * f [MHz] * 1e-3
        # I_dyn [mA] = P_dyn [mW] / Vdd [V] = C_eff [pF] * Vdd [V] * f [MHz] * 1e-3
        dynamic_current_ma = eff_switching_cap_pf * vdd_nominal_v * target_freq_mhz * 1e-3
        peak_current_ma = round(dynamic_current_ma * burst_surge_factor + leakage_current_ma, 4)
        peak_power_mw = round(peak_current_ma * vdd_nominal_v, 4)

        claims_list = [
            claim("zero_guess_physical_params", BOUNDED),
            claim("upper_bound_proven", BOUNDED if upper_bound_proven else UNKNOWN),
        ]

        counterexample = None
        current_within_budget = True
        if max_allowable_current_ma is not None:
            current_within_budget = peak_current_ma <= max_allowable_current_ma
            claims_list.append(
                claim(
                    "peak_current_within_budget",
                    BOUNDED if current_within_budget else REFUTED,
                    "" if current_within_budget else f"peak_current_ma={peak_current_ma} > max_allowable_current_ma={max_allowable_current_ma}",
                )
            )
            if not current_within_budget:
                counterexample = trace(
                    name,
                    "peak_current_within_budget",
                    "invariant",
                    [(None, {
                        "peak_current_ma": peak_current_ma,
                        "max_allowable_current_ma": max_allowable_current_ma,
                        "max_burst_toggle_alpha": max_burst_toggle_alpha,
                        "worst_case_active_blocks": active_blocks,
                    })],
                    source="z3",
                    minimal=True,
                )

        envelope_core: dict[str, Any] = {
            "schema": HW_ENVELOPE_SCHEMA,
            "domain": "domain_iv_hardware_eda",
            "design_id": name,
            "clock_domain": clock_domain_name,
            "max_burst_toggle_alpha": max_burst_toggle_alpha,
            "burst_duration_cycles": burst_duration_cycles,
            "vdd_nominal_v": round(vdd_nominal_v, 6),
            "target_freq_mhz": round(target_freq_mhz, 6),
            "peak_current_ma": peak_current_ma,
            "peak_power_mw": peak_power_mw,
            "total_capacitance_pf": round(total_cap_pf, 6),
            "effective_switching_cap_pf": round(eff_switching_cap_pf, 6),
            "leakage_current_ma": round(leakage_current_ma, 6),
            "worst_case_active_blocks": active_blocks,
            "idle_blocks": idle_blocks,
            "upper_bound_proven": upper_bound_proven,
        }
        envelope_digest = digest(envelope_core)
        envelope_core["envelope_digest"] = envelope_digest
        envelope_core["chora_physics_seed"] = {
            "template": CHORA_PHYSICS_TEMPLATE,
            "schema": "aristoteles.chora.physics_template-v1",
            "design_id": name,
            "logos_envelope_ref": envelope_digest,
            "clock_domain": {
                "name": clock_domain_name,
                "target_freq_mhz": round(target_freq_mhz, 6),
                "max_burst_toggle_alpha": max_burst_toggle_alpha,
                "burst_duration_cycles": burst_duration_cycles,
            },
            "pdn_network": {
                "vdd_nominal_v": round(vdd_nominal_v, 6),
                "peak_burst_current_ma": peak_current_ma,
            },
        }

        status = worst(claims_list)
        return Outcome(
            status,
            bounds={
                "blocks": len(blocks),
                "burst_duration_cycles": burst_duration_cycles,
                "timeout_ms": timeout_ms,
            },
            claims=claims_list,
            counterexample=counterexample,
            statistics={
                "blocks": len(blocks),
                "active_blocks": len(active_blocks),
                "max_burst_toggle_alpha": max_burst_toggle_alpha,
                "peak_current_ma": peak_current_ma,
            },
            result=envelope_core,
        )

    return issue(
        Subject(name, "smt", dict(rtl_spec)),
        Backend("z3", z3.get_version_string(), None, "in-process"),
        _run,
    )
