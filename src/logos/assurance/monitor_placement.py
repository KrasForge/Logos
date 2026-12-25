"""Budgeted Clingo monitor placement with fail-closed dry-run verification (BASANOS-252).

Selects the highest-coverage subset of dry-run-verified monitors (``tp == 100%`` and ``fp == 0``)
under explicit multi-dimensional resource budgets (latency, CPU, gas, etc.). Unverified monitors
are refused fail-closed, and estimated vs. measured cost provenance is tagged transparently on
every monitor row.
"""

from __future__ import annotations

import time
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from decimal import Decimal
from typing import Any

import clingo

from .. import __version__
from ..contracts import LogosError
from ..counterexample import trace
from ..receipt import BOUNDED, REFUTED, Backend, Outcome, Subject, claim, issue
from ..runners import optimize
from ..runners.process import Limits

_SCALE = 1000  # milli-unit scaling for exact decimal costs in Clingo integer arithmetic

_PLACEMENT_ASP = """
{ pick(M) : monitor(M) }.
covered(T) :- pick(M), covers(M, T).
:- budget(D, B), #sum { C,M : pick(M), cost(M, D, C) } > B.
#const least = 0.
:- limited, #sum { W,T : covered(T), threat(T, W) } < least.
#maximize { W,T : covered(T), threat(T, W), not limited }.
"""


@dataclass(frozen=True)
class _MonitorSpec:
    id: str
    target: str
    covered_threats: tuple[str, ...]
    coverage_score: int | None
    costs: dict[str, float]
    scaled_costs: dict[str, int]
    cost_provenance: dict[str, str]
    tp_rate: float | None
    fp_count: int | None
    dry_run_verified: bool
    rejection_reasons: tuple[str, ...]


def _to_milli(value: Any, label: str) -> tuple[float, int]:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise LogosError("INVALID_DOCUMENT", f"{label} must be a non-negative number")
    dec = Decimal(str(value))
    if dec < 0:
        raise LogosError("INVALID_DOCUMENT", f"{label} cannot be negative")
    scaled = int((dec * _SCALE).to_integral_value())
    if scaled > optimize.LARGEST:
        raise LogosError("NUMBER_RANGE", f"{label} exceeds Clingo integer range")
    return float(dec), scaled


def _parse_budget(budget: Mapping[str, Any] | int | float) -> tuple[dict[str, float], dict[str, int]]:
    if isinstance(budget, (int, float)) and not isinstance(budget, bool):
        fval, sval = _to_milli(budget, "budget")
        return {"cost": fval}, {"cost": sval}
    if not isinstance(budget, Mapping) or not budget:
        raise LogosError("INVALID_DOCUMENT", "budget must be a non-empty mapping of resource limits or a non-negative number")
    float_map: dict[str, float] = {}
    scaled_map: dict[str, int] = {}
    for dim, val in sorted(budget.items()):
        if not isinstance(dim, str) or not dim:
            raise LogosError("INVALID_DOCUMENT", "budget dimension names must be non-empty strings")
        fval, sval = _to_milli(val, f"budget[{dim!r}]")
        float_map[dim] = fval
        scaled_map[dim] = sval
    return float_map, scaled_map


def _check_dry_run(entry: Mapping[str, Any]) -> tuple[float | None, int | None, bool, tuple[str, ...]]:
    """Verify dry-run replay telemetry strictly (fail-closed: requires tp == 100% and fp == 0)."""
    reasons: list[str] = []
    dry_run = entry.get("dry_run")
    source: Mapping[str, Any] = dry_run if isinstance(dry_run, Mapping) else entry

    verified_flag = source.get("verified", entry.get("dry_run_verified"))
    if verified_flag is False:
        reasons.append("dry_run_verified is false")

    # Parse true-positive rate / percentage
    tp_rate: float | None = None
    if "tp_rate" in source and source["tp_rate"] is not None:
        raw_tp = source["tp_rate"]
        if isinstance(raw_tp, bool) or not isinstance(raw_tp, (int, float)):
            reasons.append("invalid tp_rate type")
        else:
            tp_rate = float(raw_tp)
            if tp_rate < 1.0:
                reasons.append(f"tp_rate={tp_rate:.4g} < 1.0 (requires 100%)")
            elif tp_rate > 1.0:
                reasons.append(f"tp_rate={tp_rate:.4g} out of [0, 1] range")
    elif "tp_pct" in source and source["tp_pct"] is not None:
        raw_pct = source["tp_pct"]
        if isinstance(raw_pct, bool) or not isinstance(raw_pct, (int, float)):
            reasons.append("invalid tp_pct type")
        else:
            tp_rate = float(raw_pct) / 100.0
            if float(raw_pct) < 100.0:
                reasons.append(f"tp_pct={raw_pct} < 100")
            elif float(raw_pct) > 100.0:
                reasons.append(f"tp_pct={raw_pct} out of [0, 100] range")
    elif "tp" in source and source["tp"] is not None:
        raw_tp = source["tp"]
        if isinstance(raw_tp, bool) or not isinstance(raw_tp, (int, float)):
            reasons.append("invalid tp type")
        elif "tp_total" in source and source["tp_total"] is not None:
            total = source["tp_total"]
            if isinstance(total, bool) or not isinstance(total, int) or total <= 0:
                reasons.append("tp_total must be a positive integer")
            else:
                tp_rate = float(raw_tp) / float(total)
                if int(raw_tp) != total:
                    reasons.append(f"tp={raw_tp}/{total} < 100%")
        else:
            # Accept exact 1.0 (ratio) or 100 / 100.0 (percent)
            val = float(raw_tp)
            if val in (1.0, 100.0):
                tp_rate = 1.0
            else:
                tp_rate = val / 100.0 if val > 1.0 else val
                reasons.append(f"tp={raw_tp} < 100%")
    else:
        reasons.append("missing dry-run true-positive telemetry (tp/tp_rate/tp_pct)")

    # Parse false-positive count (must be explicitly present and == 0)
    fp_count: int | None = None
    raw_fp = source.get("fp_count", source.get("fp"))
    if raw_fp is None:
        reasons.append("missing dry-run false-positive telemetry (fp/fp_count)")
    elif isinstance(raw_fp, bool) or not isinstance(raw_fp, (int, float)):
        reasons.append("invalid fp_count type")
    else:
        if float(raw_fp) != 0.0:
            reasons.append(f"fp={raw_fp} > 0 (requires 0 false positives)")
        fp_count = int(raw_fp)

    is_verified = (not reasons) and (tp_rate == 1.0) and (fp_count == 0) and (verified_flag is not False)
    return tp_rate, fp_count, is_verified, tuple(reasons)


def _parse_monitors(
    monitors: Sequence[Mapping[str, Any]],
    budget_dims: Sequence[str],
) -> list[_MonitorSpec]:
    if not monitors:
        raise LogosError("VACUOUS_SPEC_ERROR", "monitors list is empty; placement would be vacuous")
    if len(monitors) > optimize.MOST_ITEMS:
        raise LogosError("INVALID_DOCUMENT", f"more than {optimize.MOST_ITEMS} monitors")

    parsed: list[_MonitorSpec] = []
    seen_ids: set[str] = set()
    for idx, entry in enumerate(monitors):
        if not isinstance(entry, Mapping):
            raise LogosError("INVALID_DOCUMENT", f"monitors[{idx}] must be an object")
        mid = entry.get("id")
        if not isinstance(mid, str) or not mid:
            raise LogosError("INVALID_DOCUMENT", f"monitors[{idx}].id must be a non-empty string")
        if mid in seen_ids:
            raise LogosError("INVALID_DOCUMENT", f"duplicate monitor id {mid!r}")
        seen_ids.add(mid)

        target = str(entry.get("target") or entry.get("substrate") or "generic")

        raw_threats = entry.get("covered_threats") if "covered_threats" in entry else entry.get("coverage")
        threats: tuple[str, ...] = ()
        cov_score: int | None = None
        if isinstance(raw_threats, list):
            if any(not isinstance(t, str) or not t for t in raw_threats):
                raise LogosError("INVALID_DOCUMENT", f"monitors[{idx}] covered_threats must be non-empty strings")
            threats = tuple(sorted(set(raw_threats)))
        elif isinstance(raw_threats, int) and not isinstance(raw_threats, bool):
            cov_score = raw_threats
        elif "coverage_score" in entry or "value" in entry:
            raw_val = entry.get("coverage_score", entry.get("value"))
            if isinstance(raw_val, bool) or not isinstance(raw_val, int) or raw_val < 0:
                raise LogosError("INVALID_DOCUMENT", f"monitors[{idx}] coverage_score/value must be a non-negative integer")
            cov_score = raw_val

        # Extract resource costs + explicit provenance (measured vs. estimated)
        costs_obj = entry.get("costs")
        raw_costs: Mapping[str, Any] = costs_obj if isinstance(costs_obj, Mapping) else {}
        basis_obj = entry.get("cost_provenance")
        raw_basis: Mapping[str, Any] = basis_obj if isinstance(basis_obj, Mapping) else {}
        est_obj = entry.get("estimated_costs")
        estimated_dims = set(est_obj) if isinstance(est_obj, list) else set()
        default_estimated = bool(entry.get("cost_estimated", True)) if "cost_estimated" in entry else None

        costs: dict[str, float] = {}
        scaled_costs: dict[str, int] = {}
        provenance: dict[str, str] = {}
        all_dims = sorted(set(budget_dims) | set(raw_costs.keys()))
        for dim in all_dims:
            if dim in raw_costs:
                val = raw_costs[dim]
            elif dim in entry:
                val = entry[dim]
            else:
                val = 0
            fval, sval = _to_milli(val, f"monitor {mid!r} cost[{dim!r}]")
            costs[dim] = fval
            scaled_costs[dim] = sval
            if dim in raw_basis:
                basis = str(raw_basis[dim]).lower()
                provenance[dim] = "measured" if basis == "measured" else "estimated"
            elif dim in estimated_dims:
                provenance[dim] = "estimated"
            elif default_estimated is not None:
                provenance[dim] = "estimated" if default_estimated else "measured"
            else:
                # Fail-transparent: unspecified cost provenance is explicitly tagged as estimated.
                provenance[dim] = "estimated"

        tp_rate, fp_count, verified, reasons = _check_dry_run(entry)
        parsed.append(
            _MonitorSpec(
                id=mid,
                target=target,
                covered_threats=threats,
                coverage_score=cov_score,
                costs=costs,
                scaled_costs=scaled_costs,
                cost_provenance=provenance,
                tp_rate=tp_rate,
                fp_count=fp_count,
                dry_run_verified=verified,
                rejection_reasons=reasons,
            )
        )
    return parsed


def _build_threat_universe(
    monitors: Sequence[_MonitorSpec],
    threat_weights: Mapping[str, int] | None,
) -> tuple[list[str], dict[str, int], list[set[str]]]:
    threat_w: dict[str, int] = {}
    mon_threats: list[set[str]] = []
    for mon in monitors:
        if mon.covered_threats:
            mon_set = set(mon.covered_threats)
            for t in mon_set:
                w = int(threat_weights[t]) if (threat_weights and t in threat_weights) else 1
                if w < 0:
                    raise LogosError("INVALID_DOCUMENT", f"threat weight for {t!r} must be non-negative")
                threat_w[t] = w
            mon_threats.append(mon_set)
        elif mon.coverage_score and mon.coverage_score > 0:
            synth = f"__score__:{mon.id}"
            threat_w[synth] = mon.coverage_score
            mon_threats.append({synth})
        else:
            mon_threats.append(set())
    ordered_threats = sorted(threat_w)
    if sum(threat_w.values()) > optimize.LARGEST:
        raise LogosError("NUMBER_RANGE", f"total threat weights exceed {optimize.LARGEST}")
    return ordered_threats, threat_w, mon_threats


def _solve_clingo_placement(
    monitors: Sequence[_MonitorSpec],
    budget_scaled: Mapping[str, int],
    ordered_threats: Sequence[str],
    threat_weights: Mapping[str, int],
    mon_threats: Sequence[set[str]],
    deadline: float,
) -> list[int]:
    dims = sorted(budget_scaled)
    dim_idx = {d: i for i, d in enumerate(dims)}
    threat_idx = {t: i for i, t in enumerate(ordered_threats)}

    for dim in dims:
        if sum(m.scaled_costs.get(dim, 0) for m in monitors) > optimize.LARGEST:
            raise LogosError("NUMBER_RANGE", f"sum of costs on dimension {dim!r} exceeds Clingo integer range")

    facts: list[str] = []
    for d in dims:
        facts.append(f"budget({dim_idx[d]},{budget_scaled[d]}).")
    for t in ordered_threats:
        facts.append(f"threat({threat_idx[t]},{threat_weights[t]}).")
    for m_idx, mon in enumerate(monitors):
        facts.append(f"monitor({m_idx}).")
        for d in dims:
            c = mon.scaled_costs.get(d, 0)
            if c > 0:
                facts.append(f"cost({m_idx},{dim_idx[d]},{c}).")
        for t in sorted(mon_threats[m_idx]):
            facts.append(f"covers({m_idx},{threat_idx[t]}).")

    answer = optimize.Asp(_PLACEMENT_ASP, facts, deadline).solve()
    if answer is None or not answer[1]:
        raise LogosError("SOLVER_ERROR", "clingo did not prove an optimal monitor placement")
    best_picked = sorted(s.arguments[0].number for s in answer[0] if s.name == "pick")
    covered = set().union(*(mon_threats[i] for i in best_picked)) if best_picked else set()
    best_value = sum(threat_weights[t] for t in covered)

    # Lexicographic tie-breaking in input order matching optimize._first
    asp_tie = optimize.Asp(_PLACEMENT_ASP, [*facts, "limited."], deadline, ("-c", f"least={best_value}"))
    fixed: list[tuple[clingo.Symbol, bool]] = []
    known = list(best_picked)
    for m_idx in range(len(monitors)):
        want = (clingo.Function("pick", [clingo.Number(m_idx)]), True)
        if m_idx in known and all(k in known for k, (_, on) in enumerate(fixed) if on):
            fixed.append(want)
            continue
        better = asp_tie.solve([*fixed, want])
        if better is not None:
            known = sorted(s.arguments[0].number for s in better[0] if s.name == "pick")
        fixed.append((want[0], better is not None))
    return [i for i, (_, on) in enumerate(fixed) if on]


def _solve_exact_fallback_placement(
    monitors: Sequence[_MonitorSpec],
    budget_scaled: Mapping[str, int],
    threat_weights: Mapping[str, int],
    mon_threats: Sequence[set[str]],
) -> list[int]:
    """Deterministic exact branch-and-bound fallback matching Clingo's optimal placement."""
    dims = sorted(budget_scaled)
    n = len(monitors)
    best_val = -1
    best_set: list[int] = []

    # Suffix union of threats for tight upper bound
    suffix_union: list[set[str]] = [set() for _ in range(n + 1)]
    for i in range(n - 1, -1, -1):
        suffix_union[i] = suffix_union[i + 1] | mon_threats[i]

    def _dfs(idx: int, spent: list[int], covered: set[str], chosen: list[int]) -> None:
        nonlocal best_val, best_set
        cur_val = sum(threat_weights[t] for t in covered)
        if cur_val > best_val:
            best_val = cur_val
            best_set = list(chosen)
        if idx >= n:
            return
        max_possible = sum(threat_weights[t] for t in (covered | suffix_union[idx]))
        if max_possible <= best_val:
            return
        # Try including idx first so equal-value ties go to lexicographically first subset.
        next_spent = [spent[d_i] + monitors[idx].scaled_costs.get(d, 0) for d_i, d in enumerate(dims)]
        if all(next_spent[d_i] <= budget_scaled[d] for d_i, d in enumerate(dims)):
            chosen.append(idx)
            _dfs(idx + 1, next_spent, covered | mon_threats[idx], chosen)
            chosen.pop()
        _dfs(idx + 1, spent, covered, chosen)

    _dfs(0, [0] * len(dims), set(), [])
    return best_set


def _format_monitor_row(mon: _MonitorSpec) -> dict[str, Any]:
    return {
        "id": mon.id,
        "target": mon.target,
        "covered_threats": list(mon.covered_threats),
        "costs": dict(mon.costs),
        "cost_provenance": dict(mon.cost_provenance),
        "has_estimated_costs": any(v == "estimated" for v in mon.cost_provenance.values()),
        "dry_run": {
            "tp_rate": mon.tp_rate,
            "fp_count": mon.fp_count,
            "verified": mon.dry_run_verified,
        },
    }


def solve_monitor_placement(
    monitors: Sequence[Mapping[str, Any]],
    budget: Mapping[str, Any] | int | float,
    *,
    name: str = "monitor_placement",
    threat_weights: Mapping[str, int] | None = None,
    allow_partial: bool = False,
    use_clingo: bool = True,
    limits: Limits = Limits(),  # noqa: B008
) -> dict[str, Any]:
    """Select the highest-coverage subset of dry-run-verified monitors under explicit budgets.

    Refuses any unverified monitor (``tp < 100%``, ``fp > 0``, or missing dry-run telemetry)
    fail-closed (returning ``REFUTED`` with ``UNVERIFIED_MONITOR_ERROR`` unless ``allow_partial=True``
    explicitly filters them out while recording every rejection). Transparently tags ``estimated``
    vs. ``measured`` cost provenance on every row.
    """
    raw_monitors = list(monitors)

    def _run() -> Outcome:
        budget_floats, budget_scaled = _parse_budget(budget)
        dims = sorted(budget_floats)
        parsed = _parse_monitors(raw_monitors, dims)

        rejected = [
            {**_format_monitor_row(m), "rejection_reasons": list(m.rejection_reasons)}
            for m in parsed
            if not m.dry_run_verified
        ]
        verified = [m for m in parsed if m.dry_run_verified]

        if rejected and (not allow_partial or not verified):
            rejected_ids = [r["id"] for r in rejected]
            ce = trace(
                name,
                "all_monitors_dryrun_verified",
                "witness",
                [(None, {"rejected_ids": rejected_ids, "rejected_monitors": rejected})],
                source="clingo" if use_clingo else "exact_fallback",
                minimal=True,
            )
            return Outcome(
                REFUTED,
                bounds={"monitors": len(parsed), "budget": budget_floats, "method": "refused"},
                claims=[claim("all_monitors_dryrun_verified", REFUTED, f"refused unverified monitors: {', '.join(rejected_ids)}")],
                counterexample=ce,
                error=("UNVERIFIED_MONITOR_ERROR", f"refused unverified monitor(s): {', '.join(rejected_ids)}"),
                statistics={"total_monitors": len(parsed), "verified": len(verified), "rejected": len(rejected)},
                result={
                    "picked": [],
                    "selected": [],
                    "rejected": rejected,
                    "covered_threats": [],
                    "coverage_score": 0,
                    "totals": dict.fromkeys(dims, 0.0),
                    "budget": budget_floats,
                    "has_estimated_costs": False,
                    "method": "refused",
                },
            )

        ordered_threats, weights_map, mon_threats = _build_threat_universe(verified, threat_weights)

        method = "clingo"
        picked_indices: list[int]
        if use_clingo:
            try:
                picked_indices = _solve_clingo_placement(
                    verified,
                    budget_scaled,
                    ordered_threats,
                    weights_map,
                    mon_threats,
                    time.monotonic() + limits.seconds,
                )
            except (ImportError, LogosError) as err:
                if isinstance(err, LogosError) and err.code in ("NUMBER_RANGE", "TIMEOUT", "INVALID_DOCUMENT"):
                    raise
                picked_indices = _solve_exact_fallback_placement(verified, budget_scaled, weights_map, mon_threats)
                method = "exact_fallback"
        else:
            picked_indices = _solve_exact_fallback_placement(verified, budget_scaled, weights_map, mon_threats)
            method = "exact_fallback"

        selected_mons = [verified[i] for i in picked_indices]
        # Independent budget verification
        for dim in dims:
            total_scaled = sum(m.scaled_costs.get(dim, 0) for m in selected_mons)
            if total_scaled > budget_scaled[dim]:
                raise LogosError("SOLVER_ERROR", f"selected monitor placement exceeds budget on {dim!r}")

        totals = {
            dim: round(sum(m.costs.get(dim, 0.0) for m in selected_mons), 6)
            for dim in dims
        }
        covered_raw = set().union(*(mon_threats[i] for i in picked_indices)) if picked_indices else set()
        coverage_score = sum(weights_map[t] for t in covered_raw)
        covered_named = sorted(t for t in covered_raw if not t.startswith("__score__:"))
        selected_rows = [_format_monitor_row(m) for m in selected_mons]
        any_estimated = any(row["has_estimated_costs"] for row in selected_rows)

        claims_list = [
            claim("all_selected_dryrun_verified", BOUNDED),
            claim("within_budget", BOUNDED),
            claim("optimal_coverage", BOUNDED),
        ]
        return Outcome(
            BOUNDED,
            bounds={"monitors": len(verified), "budget": budget_floats, "method": method},
            claims=claims_list,
            statistics={
                "total_monitors": len(parsed),
                "verified": len(verified),
                "rejected": len(rejected),
                "selected": len(selected_rows),
                "coverage_score": coverage_score,
            },
            result={
                "picked": [m.id for m in selected_mons],
                "selected": selected_rows,
                "rejected": rejected,
                "covered_threats": covered_named,
                "coverage_score": coverage_score,
                "totals": totals,
                "budget": budget_floats,
                "has_estimated_costs": any_estimated,
                "method": method,
            },
        )

    backend_name = "clingo" if use_clingo else "exact-fallback"
    return issue(
        Subject(name, "optimization", {"monitors": raw_monitors, "budget": budget}),
        Backend(backend_name, clingo.__version__ if use_clingo else __version__, None, "in-process"),
        _run,
    )
