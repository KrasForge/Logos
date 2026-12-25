"""Clingo ASP (with exact deterministic fallback) PCB power-tree & IO voltage solver (ADR-0018, MORPHE-112).

Verifies board-level power-rail sequencing order (regulator parent/child dependencies and explicit
before/after rules) and inter-rail IO voltage compatibility (``V_IH`` / ``V_IL`` / ``V_DD`` /
overvoltage clamp diodes) for ``/pcb-check``, catching invalid sequencing orders, cyclic rail
dependencies, or unshifted ``3.3V -> 1.8V`` IO crossings.
"""

from __future__ import annotations

import time
from collections import deque
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from typing import Any

import clingo

from .. import __version__
from ..contracts import LogosError
from ..counterexample import trace
from ..receipt import BOUNDED, REFUTED, Backend, Outcome, Subject, claim, issue, worst
from ..runners import optimize
from ..runners.process import Limits

_SEQ_ASP = """
1 { stage(R, S) : step(S) } 1 :- rail(R).
:- must_precede(A, B), stage(A, SA), stage(B, SB), SA >= SB.
:- must_not_follow(A, B), stage(A, SA), stage(B, SB), SA > SB.
#minimize { S,R : stage(R, S) }.
"""

_IO_ASP = """
io_violation(Net, "overvoltage_unshifted") :-
    io_edge(Net, DriverVdd, _Voh, _Vol, _RcvVdd, _Vih, _Vil, RcvVmax, 0),
    DriverVdd > RcvVmax.

io_violation(Net, "vih_margin_violation") :-
    io_edge(Net, _DriverVdd, Voh, _Vol, _RcvVdd, Vih, _Vil, _RcvVmax, 0),
    Voh < Vih.

io_violation(Net, "vil_margin_violation") :-
    io_edge(Net, _DriverVdd, _Voh, Vol, _RcvVdd, _Vih, Vil, _RcvVmax, 0),
    Vol > Vil.
"""


@dataclass(frozen=True)
class _Rail:
    id: str
    voltage_mv: int
    parent: str | None
    max_current_ma: float | None
    load_current_ma: float


@dataclass(frozen=True)
class _SeqRule:
    before: str
    after: str
    strict: bool
    reason: str


@dataclass(frozen=True)
class _IoCrossing:
    net: str
    src_rail: str
    dst_rail: str
    driver_vdd_mv: int
    driver_voh_min_mv: int
    driver_vol_max_mv: int
    receiver_vdd_mv: int
    receiver_vih_min_mv: int
    receiver_vil_max_mv: int
    receiver_vmax_mv: int
    level_shifter: bool


def _to_mv(value: Any, label: str, *, allow_zero: bool = False) -> int:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise LogosError("INVALID_DOCUMENT", f"{label} must be a voltage in Volts")
    f = float(value)
    if (allow_zero and f < 0.0) or (not allow_zero and f <= 0.0):
        raise LogosError("INVALID_DOCUMENT", f"{label} must be positive, got {f}")
    return round(f * 1000)


def _parse_rails(raw_rails: Any) -> dict[str, _Rail]:
    if not isinstance(raw_rails, list) or not raw_rails:
        raise LogosError("VACUOUS_SPEC_ERROR", "power_tree.rails must be a non-empty list of power rails")
    rails: dict[str, _Rail] = {}
    for idx, entry in enumerate(raw_rails):
        if not isinstance(entry, Mapping):
            raise LogosError("INVALID_DOCUMENT", f"rails[{idx}] must be an object")
        rid = entry.get("id")
        if not isinstance(rid, str) or not rid:
            raise LogosError("INVALID_DOCUMENT", f"rails[{idx}].id must be a non-empty string")
        if rid in rails:
            raise LogosError("INVALID_DOCUMENT", f"duplicate rail id {rid!r}")
        if "voltage_v" not in entry or entry["voltage_v"] is None:
            raise LogosError("NEEDS_PARAMETERS", f"rail {rid!r} missing voltage_v")
        voltage_mv = _to_mv(entry["voltage_v"], f"rail {rid!r}.voltage_v")
        parent_raw = entry.get("parent")
        parent: str | None = None
        if parent_raw is not None:
            if not isinstance(parent_raw, str) or not parent_raw:
                raise LogosError("INVALID_DOCUMENT", f"rail {rid!r}.parent must be a non-empty string or null")
            parent = parent_raw
        max_i: float | None = None
        if "max_current_ma" in entry and entry["max_current_ma"] is not None:
            raw_mi = entry["max_current_ma"]
            if isinstance(raw_mi, bool) or not isinstance(raw_mi, (int, float)) or float(raw_mi) <= 0:
                raise LogosError("INVALID_DOCUMENT", f"rail {rid!r}.max_current_ma must be > 0")
            max_i = float(raw_mi)
        load_i_raw = entry.get("load_current_ma", 0.0)
        if isinstance(load_i_raw, bool) or not isinstance(load_i_raw, (int, float)) or float(load_i_raw) < 0:
            raise LogosError("INVALID_DOCUMENT", f"rail {rid!r}.load_current_ma must be >= 0")
        rails[rid] = _Rail(rid, voltage_mv, parent, max_i, float(load_i_raw))

    for rail in rails.values():
        if rail.parent is not None and rail.parent not in rails:
            raise LogosError("INVALID_DOCUMENT", f"rail {rail.id!r} references unknown parent {rail.parent!r}")
    return rails


def _parse_rules(rails: Mapping[str, _Rail], raw_rules: Any) -> list[_SeqRule]:
    rules: list[_SeqRule] = []
    # Regulator parent must strictly precede child rail
    for rail in rails.values():
        if rail.parent is not None:
            rules.append(_SeqRule(rail.parent, rail.id, True, f"regulator_parent({rail.parent}->{rail.id})"))

    if raw_rules is None:
        return rules
    if not isinstance(raw_rules, list):
        raise LogosError("INVALID_DOCUMENT", "sequencing_rules must be a list")
    for idx, entry in enumerate(raw_rules):
        if not isinstance(entry, Mapping):
            raise LogosError("INVALID_DOCUMENT", f"sequencing_rules[{idx}] must be an object")
        before = entry.get("before")
        after = entry.get("after")
        if before not in rails or after not in rails:
            raise LogosError("INVALID_DOCUMENT", f"sequencing_rules[{idx}] references unknown rail(s): {before!r} -> {after!r}")
        strict = bool(entry.get("strict", True))
        reason = str(entry.get("reason") or f"rule({before}->{after})")
        rules.append(_SeqRule(str(before), str(after), strict, reason))
    return rules


def _parse_io_crossings(rails: Mapping[str, _Rail], raw_crossings: Any) -> list[_IoCrossing]:
    if raw_crossings is None:
        return []
    if not isinstance(raw_crossings, list):
        raise LogosError("INVALID_DOCUMENT", "io_crossings must be a list")
    crossings: list[_IoCrossing] = []
    for idx, entry in enumerate(raw_crossings):
        if not isinstance(entry, Mapping):
            raise LogosError("INVALID_DOCUMENT", f"io_crossings[{idx}] must be an object")
        net = str(entry.get("net") or entry.get("id") or f"net_{idx}")
        src = entry.get("src_rail")
        dst = entry.get("dst_rail")
        if src not in rails or dst not in rails:
            raise LogosError("INVALID_DOCUMENT", f"io_crossings[{idx}] ({net!r}) references unknown rail(s): {src!r}->{dst!r}")
        src_r = rails[str(src)]
        dst_r = rails[str(dst)]

        driver_vdd = _to_mv(entry["driver_vdd_v"], f"{net}.driver_vdd_v") if entry.get("driver_vdd_v") is not None else src_r.voltage_mv
        receiver_vdd = _to_mv(entry["receiver_vdd_v"], f"{net}.receiver_vdd_v") if entry.get("receiver_vdd_v") is not None else dst_r.voltage_mv
        driver_voh = _to_mv(entry["driver_voh_min_v"], f"{net}.driver_voh_min_v", allow_zero=True) if entry.get("driver_voh_min_v") is not None else round(driver_vdd * 0.8)
        driver_vol = _to_mv(entry["driver_vol_max_v"], f"{net}.driver_vol_max_v", allow_zero=True) if entry.get("driver_vol_max_v") is not None else min(400, round(driver_vdd * 0.15))
        receiver_vih = _to_mv(entry["receiver_vih_min_v"], f"{net}.receiver_vih_min_v", allow_zero=True) if entry.get("receiver_vih_min_v") is not None else round(receiver_vdd * 0.7)
        receiver_vil = _to_mv(entry["receiver_vil_max_v"], f"{net}.receiver_vil_max_v", allow_zero=True) if entry.get("receiver_vil_max_v") is not None else round(receiver_vdd * 0.3)

        if entry.get("receiver_vmax_v") is not None:
            receiver_vmax = _to_mv(entry["receiver_vmax_v"], f"{net}.receiver_vmax_v")
        elif entry.get("overvoltage_tolerant_v") is not None:
            receiver_vmax = _to_mv(entry["overvoltage_tolerant_v"], f"{net}.overvoltage_tolerant_v")
        else:
            # Standard CMOS ESD clamp diode absolute max: V_DD + 0.3 V
            receiver_vmax = receiver_vdd + 300

        level_shifter = bool(entry.get("level_shifter", False))
        crossings.append(
            _IoCrossing(
                net=net,
                src_rail=str(src),
                dst_rail=str(dst),
                driver_vdd_mv=driver_vdd,
                driver_voh_min_mv=driver_voh,
                driver_vol_max_mv=driver_vol,
                receiver_vdd_mv=receiver_vdd,
                receiver_vih_min_mv=receiver_vih,
                receiver_vil_max_mv=receiver_vil,
                receiver_vmax_mv=receiver_vmax,
                level_shifter=level_shifter,
            )
        )
    return crossings


def _solve_sequence_clingo(
    rail_ids: Sequence[str],
    rules: Sequence[_SeqRule],
    deadline: float,
) -> dict[str, int] | None:
    idx_of = {r: i for i, r in enumerate(rail_ids)}
    n = len(rail_ids)
    facts = [f"rail({i})." for i in range(n)] + [f"step({s})." for s in range(1, n + 1)]
    for rule in rules:
        pred = "must_precede" if rule.strict else "must_not_follow"
        facts.append(f"{pred}({idx_of[rule.before]},{idx_of[rule.after]}).")
    ans = optimize.Asp(_SEQ_ASP, facts, deadline).solve()
    if ans is None:
        return None
    stages: dict[str, int] = {}
    for sym in ans[0]:
        if sym.name == "stage":
            stages[rail_ids[sym.arguments[0].number]] = sym.arguments[1].number
    return stages


def _solve_sequence_fallback(
    rail_ids: Sequence[str],
    rules: Sequence[_SeqRule],
) -> dict[str, int] | None:
    """Exact Bellman-Ford / longest-path stage assignment (minimum stage >= 1 satisfying all rules)."""
    stages = dict.fromkeys(rail_ids, 1)
    n = len(rail_ids)
    for _ in range(n + 1):
        changed = False
        for rule in rules:
            min_after = stages[rule.before] + (1 if rule.strict else 0)
            if stages[rule.after] < min_after:
                stages[rule.after] = min_after
                if stages[rule.after] > n:
                    return None  # Positive-weight cycle => UNSAT
                changed = True
        if not changed:
            return stages
    return None


def _find_dependency_cycle(rail_ids: Sequence[str], rules: Sequence[_SeqRule]) -> list[str]:
    """Find a concrete conflicting sequencing cycle for UNSAT counterexamples."""
    adj: dict[str, list[tuple[str, bool]]] = {r: [] for r in rail_ids}
    for rule in rules:
        adj[rule.before].append((rule.after, rule.strict))

    for start in rail_ids:
        # BFS for a path from start back to start containing at least one strict edge
        queue: deque[tuple[str, list[str], bool]] = deque([(start, [start], False)])
        seen: set[tuple[str, bool]] = set()
        while queue:
            node, path, has_strict = queue.popleft()
            for nxt, is_strict in adj[node]:
                nxt_strict = has_strict or is_strict
                if nxt == start and nxt_strict:
                    return [*path, start]
                state = (nxt, nxt_strict)
                if nxt not in path and state not in seen:
                    seen.add(state)
                    queue.append((nxt, [*path, nxt], nxt_strict))
    return []


def _solve_io_clingo(crossings: Sequence[_IoCrossing], deadline: float) -> list[dict[str, Any]]:
    if not crossings:
        return []
    facts: list[str] = []
    for idx, c in enumerate(crossings):
        sh = 1 if c.level_shifter else 0
        facts.append(
            f"io_edge({idx},{c.driver_vdd_mv},{c.driver_voh_min_mv},{c.driver_vol_max_mv},"
            f"{c.receiver_vdd_mv},{c.receiver_vih_min_mv},{c.receiver_vil_max_mv},{c.receiver_vmax_mv},{sh})."
        )
    ans = optimize.Asp(_IO_ASP, facts, deadline).solve()
    if ans is None:
        raise LogosError("SOLVER_ERROR", "clingo returned no model for IO voltage compatibility check")
    violations: list[dict[str, Any]] = []
    for sym in ans[0]:
        if sym.name == "io_violation":
            c = crossings[sym.arguments[0].number]
            kind = sym.arguments[1].string
            violations.append(_format_io_violation(c, kind))
    violations.sort(key=lambda v: (v["net"], v["kind"]))
    return violations


def _solve_io_fallback(crossings: Sequence[_IoCrossing]) -> list[dict[str, Any]]:
    violations: list[dict[str, Any]] = []
    for c in crossings:
        if c.level_shifter:
            continue
        if c.driver_vdd_mv > c.receiver_vmax_mv:
            violations.append(_format_io_violation(c, "overvoltage_unshifted"))
        if c.driver_voh_min_mv < c.receiver_vih_min_mv:
            violations.append(_format_io_violation(c, "vih_margin_violation"))
        if c.driver_vol_max_mv > c.receiver_vil_max_mv:
            violations.append(_format_io_violation(c, "vil_margin_violation"))
    violations.sort(key=lambda v: (v["net"], v["kind"]))
    return violations


def _format_io_violation(c: _IoCrossing, kind: str) -> dict[str, Any]:
    return {
        "net": c.net,
        "kind": kind,
        "src_rail": c.src_rail,
        "dst_rail": c.dst_rail,
        "driver_vdd_v": round(c.driver_vdd_mv / 1000.0, 4),
        "driver_voh_min_v": round(c.driver_voh_min_mv / 1000.0, 4),
        "driver_vol_max_v": round(c.driver_vol_max_mv / 1000.0, 4),
        "receiver_vdd_v": round(c.receiver_vdd_mv / 1000.0, 4),
        "receiver_vih_min_v": round(c.receiver_vih_min_mv / 1000.0, 4),
        "receiver_vil_max_v": round(c.receiver_vil_max_mv / 1000.0, 4),
        "receiver_vmax_v": round(c.receiver_vmax_mv / 1000.0, 4),
        "level_shifter": c.level_shifter,
    }


def _check_proposed_sequence(
    proposed: Any,
    rails: Mapping[str, _Rail],
    rules: Sequence[_SeqRule],
) -> tuple[dict[str, int] | None, list[dict[str, Any]]]:
    if proposed is None:
        return None, []
    stages: dict[str, int] = {}
    if isinstance(proposed, list):
        for idx, item in enumerate(proposed, start=1):
            if isinstance(item, str):
                if item not in rails:
                    raise LogosError("INVALID_DOCUMENT", f"proposed_sequence references unknown rail {item!r}")
                stages[item] = idx
            elif isinstance(item, list):
                for r in item:
                    if not isinstance(r, str) or r not in rails:
                        raise LogosError("INVALID_DOCUMENT", f"proposed_sequence stage {idx} has unknown rail {r!r}")
                    stages[r] = idx
            else:
                raise LogosError("INVALID_DOCUMENT", "proposed_sequence list elements must be rail ids or stage lists")
    elif isinstance(proposed, Mapping):
        for rid, st in proposed.items():
            if rid not in rails:
                raise LogosError("INVALID_DOCUMENT", f"proposed_sequence references unknown rail {rid!r}")
            if isinstance(st, bool) or not isinstance(st, int) or st < 1:
                raise LogosError("INVALID_DOCUMENT", f"proposed_sequence[{rid!r}] must be a positive integer stage")
            stages[str(rid)] = st
    else:
        raise LogosError("INVALID_DOCUMENT", "proposed_sequence must be a list or rail->stage mapping")

    missing = sorted(set(rails) - set(stages))
    if missing:
        raise LogosError("INVALID_DOCUMENT", f"proposed_sequence omits rail(s): {', '.join(missing)}")

    violations: list[dict[str, Any]] = []
    for rule in rules:
        s_before = stages[rule.before]
        s_after = stages[rule.after]
        bad = (s_before >= s_after) if rule.strict else (s_before > s_after)
        if bad:
            violations.append({
                "before": rule.before,
                "after": rule.after,
                "strict": rule.strict,
                "before_stage": s_before,
                "after_stage": s_after,
                "reason": rule.reason,
            })
    return stages, violations


def _check_current_budgets(rails: Mapping[str, _Rail]) -> list[dict[str, Any]]:
    children: dict[str, list[str]] = {r: [] for r in rails}
    for r in rails.values():
        if r.parent is not None:
            children[r.parent].append(r.id)

    memo: dict[str, float] = {}

    def total_load(rid: str, visiting: set[str]) -> float:
        if rid in memo:
            return memo[rid]
        if rid in visiting:
            return rails[rid].load_current_ma
        visiting.add(rid)
        total = rails[rid].load_current_ma + sum(total_load(ch, visiting) for ch in children[rid])
        visiting.remove(rid)
        memo[rid] = total
        return total

    violations: list[dict[str, Any]] = []
    for rid in sorted(rails):
        rail = rails[rid]
        if rail.max_current_ma is not None:
            load = round(total_load(rid, set()), 4)
            if load > rail.max_current_ma:
                violations.append({
                    "rail": rid,
                    "total_load_ma": load,
                    "max_current_ma": rail.max_current_ma,
                })
    return violations


def verify_power_tree(
    power_tree: Mapping[str, Any],
    *,
    name: str = "pcb_power_tree",
    use_clingo: bool = True,
    limits: Limits = Limits(),  # noqa: B008
) -> dict[str, Any]:
    """Verify PCB power-tree rail sequencing and IO voltage compatibility via Clingo ASP (with exact fallback).

    Catches cyclic rail dependencies, invalid ``proposed_sequence`` power-up orders, rail current
    overloads, and unshifted IO voltage crossings (e.g., ``3.3V -> 1.8V`` overvoltage or ``V_OH < V_IH``
    / ``V_OL > V_IL`` margin violations).
    """
    if not isinstance(power_tree, Mapping):
        raise LogosError("INVALID_DOCUMENT", "power_tree must be a JSON object")

    spec_name = str(power_tree.get("name") or name)

    def _run() -> Outcome:
        rails = _parse_rails(power_tree.get("rails"))
        rail_ids = sorted(rails.keys())
        rules = _parse_rules(rails, power_tree.get("sequencing_rules"))
        crossings = _parse_io_crossings(rails, power_tree.get("io_crossings"))
        proposed_stages, proposed_violations = _check_proposed_sequence(
            power_tree.get("proposed_sequence"), rails, rules
        )
        current_violations = _check_current_budgets(rails)

        deadline = time.monotonic() + limits.seconds
        method = "clingo"
        if use_clingo:
            try:
                solved_stages = _solve_sequence_clingo(rail_ids, rules, deadline)
                io_violations = _solve_io_clingo(crossings, deadline)
            except (ImportError, LogosError) as err:
                if isinstance(err, LogosError) and err.code in ("TIMEOUT", "INVALID_DOCUMENT"):
                    raise
                solved_stages = _solve_sequence_fallback(rail_ids, rules)
                io_violations = _solve_io_fallback(crossings)
                method = "exact_fallback"
        else:
            solved_stages = _solve_sequence_fallback(rail_ids, rules)
            io_violations = _solve_io_fallback(crossings)
            method = "exact_fallback"

        cycle = [] if solved_stages is not None else _find_dependency_cycle(rail_ids, rules)
        seq_feasible = solved_stages is not None
        proposed_ok = len(proposed_violations) == 0
        io_ok = len(io_violations) == 0
        current_ok = len(current_violations) == 0

        claims_list = [
            claim("rail_sequencing_satisfiable", BOUNDED if seq_feasible else REFUTED,
                  "" if seq_feasible else f"cyclic rail dependency: {' -> '.join(cycle)}"),
            claim("proposed_sequence_valid", BOUNDED if proposed_ok else REFUTED,
                  "" if proposed_ok else f"{len(proposed_violations)} invalid sequencing transition(s)"),
            claim("io_voltage_compatible", BOUNDED if io_ok else REFUTED,
                  "" if io_ok else f"{len(io_violations)} IO voltage compatibility violation(s)"),
            claim("rail_current_within_limits", BOUNDED if current_ok else REFUTED,
                  "" if current_ok else f"{len(current_violations)} overloaded power rail(s)"),
        ]

        ordered_sequence: list[dict[str, Any]] = []
        if solved_stages is not None:
            by_stage: dict[int, list[str]] = {}
            for rid, st in sorted(solved_stages.items()):
                by_stage.setdefault(st, []).append(rid)
            for st in sorted(by_stage):
                ordered_sequence.append({"stage": st, "rails": sorted(by_stage[st])})

        status = worst(claims_list)
        counterexample = None
        if status == REFUTED:
            counterexample = trace(
                spec_name,
                "pcb_power_tree_valid",
                "invariant",
                [(None, {
                    "dependency_cycle": cycle,
                    "sequencing_violations": proposed_violations,
                    "io_violations": io_violations,
                    "current_violations": current_violations,
                })],
                source=method,
                minimal=True,
            )

        return Outcome(
            status,
            bounds={"rails": len(rails), "rules": len(rules), "io_crossings": len(crossings), "method": method},
            claims=claims_list,
            counterexample=counterexample,
            statistics={
                "rails": len(rails),
                "io_crossings": len(crossings),
                "sequencing_violations": len(proposed_violations),
                "io_violations": len(io_violations),
                "current_violations": len(current_violations),
            },
            result={
                "method": method,
                "sequencing_satisfiable": seq_feasible,
                "dependency_cycle": cycle,
                "solved_stages": solved_stages,
                "power_up_sequence": ordered_sequence,
                "proposed_stages": proposed_stages,
                "sequencing_violations": proposed_violations,
                "io_violations": io_violations,
                "current_violations": current_violations,
            },
        )

    backend_name = "clingo" if use_clingo else "exact-fallback"
    return issue(
        Subject(spec_name, "optimization", dict(power_tree)),
        Backend(backend_name, clingo.__version__ if use_clingo else __version__, None, "in-process"),
        _run,
    )
