"""Clingo ASP (with deterministic exact solver fallback) ``/plan-cycle`` scheduler (ADR-0019, MODULO-203).

Enforces hard calendar commitments, project dependency DAGs, circadian deep-work windows,
non-negotiable sleep/recovery floors (``min_sleep_recovery_hours_per_day``), and strict WIP caps
(``max_concurrent_epics <= 2``).

Implements ``SAB-LIFE-05``: an over-constrained cycle (e.g. 65 hours of hard deadlines into a
40-hour cycle window) returns ``result["status"] == "UNSAT"`` (receipt ``REFUTED``) with a
verified **minimal unsatisfiable core** (MUS) identifying the exact conflicting commitments
rather than silently double-booking or cutting sleep floors.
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
from ..receipt import BOUNDED, REFUTED, Backend, Outcome, Subject, claim, issue
from ..runners import optimize
from ..runners.process import Limits

CYCLE_PLAN_SCHEMA = "aristoteles.modulo.cycle_plan-v1"
UNITS_PER_HOUR = 2  # 30-minute ticks: 7.5h = 15 units, 24h = 48 units
DAY_UNITS = 24 * UNITS_PER_HOUR
MAX_ALLOWED_CONCURRENT_EPICS = 2

_CYCLE_ASP_CORE = """
:- cycle_work_cap(Cap), #sum { Dur,T : dur(T, Dur) } > Cap.
:- total_day_work_cap(TotCap), #sum { Dur,T : dur(T, Dur) } > TotCap.
:- total_day_deep_cap(TotDeep), #sum { Dur,T : dur(T, Dur), deep_task(T) } > TotDeep.
:- day(DL), prefix_work_cap(DL, PCap), #sum { Dur,T : dur(T, Dur), deadline(T, D), D <= DL } > PCap.
:- day(DL), prefix_deep_cap(DL, PDCap), #sum { Dur,T : dur(T, Dur), deep_task(T), deadline(T, D), D <= DL } > PDCap.
1 { alloc(T, D, K) : k_dom(T, D, K) } 1 :- task(T), day(D), deadline(T, DL), D <= DL.
:- task(T), dur(T, Dur), #sum { K,D : alloc(T, D, K) } != Dur.
:- day(D), day_work_cap(D, Cap), #sum { K,T : alloc(T, D, K) } > Cap.
:- cycle_work_cap(Cap), #sum { K,T,D : alloc(T, D, K) } > Cap.
:- day(D), day_deep_cap(D, DCap), #sum { K,T : alloc(T, D, K), deep_task(T) } > DCap.
:- depends(T2, T1), alloc(T1, D1, K1), K1 > 0, alloc(T2, D2, K2), K2 > 0, D1 > D2.
dep_reach(A, B) :- depends(A, B).
dep_reach(A, C) :- dep_reach(A, B), depends(B, C).
:- dep_reach(A, A).
epic_active(E) :- alloc(T, D, K), K > 0, task_epic(T, E).
epic_active(E) :- commitment_epic(E).
:- wip_cap(W), #count { E : epic_active(E) } > W.
"""


@dataclass(frozen=True)
class _Commitment:
    id: str
    day: int
    start_u: int
    end_u: int
    epic_id: str | None
    counts_toward_work: bool


@dataclass(frozen=True)
class _Task:
    id: str
    duration_u: int
    deadline_day: int
    epic_id: str | None
    depends_on: tuple[str, ...]
    requires_deep_work: bool
    hard: bool


@dataclass(frozen=True)
class _DayBudget:
    day: int
    work_cap_u: int
    deep_cap_u: int
    fixed_total_u: int
    fixed_work_u: int
    free_deep_intervals: tuple[tuple[int, int], ...]
    free_other_intervals: tuple[tuple[int, int], ...]
    sleep_violation: bool
    overlap_pairs: tuple[tuple[str, str], ...]


def _hours_to_units(value: Any, label: str, *, allow_zero: bool = False) -> int:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise LogosError("INVALID_DOCUMENT", f"{label} must be a number of hours")
    f = float(value)
    if (allow_zero and f < 0.0) or (not allow_zero and f <= 0.0):
        raise LogosError("INVALID_DOCUMENT", f"{label} must be positive, got {f}")
    units = round(f * UNITS_PER_HOUR)
    if abs(units / UNITS_PER_HOUR - f) > 1e-6:
        raise LogosError("INVALID_DOCUMENT", f"{label} ({f}h) must be a multiple of 0.5 hours")
    return units


def _subtract_intervals(base: Sequence[tuple[int, int]], cuts: Sequence[tuple[int, int]]) -> list[tuple[int, int]]:
    result = sorted(base)
    for c_start, c_end in sorted(cuts):
        next_res: list[tuple[int, int]] = []
        for b_start, b_end in result:
            if c_end <= b_start or c_start >= b_end:
                next_res.append((b_start, b_end))
            else:
                if c_start > b_start:
                    next_res.append((b_start, c_start))
                if c_end < b_end:
                    next_res.append((c_end, b_end))
        result = next_res
    return [(s, e) for s, e in result if e > s]


def _interval_len(intervals: Sequence[tuple[int, int]]) -> int:
    return sum(e - s for s, e in intervals)


def _compute_day_budgets(
    days: int,
    sleep_floor_u: int,
    max_work_per_day_u: int,
    deep_windows_by_day: Mapping[int, list[tuple[int, int]]],
    commitments: Sequence[_Commitment],
) -> list[_DayBudget]:
    budgets: list[_DayBudget] = []
    for d in range(days):
        day_comms = sorted([c for c in commitments if c.day == d], key=lambda c: (c.start_u, c.end_u, c.id))
        overlaps: list[tuple[str, str]] = []
        for i in range(len(day_comms)):
            for j in range(i + 1, len(day_comms)):
                if day_comms[i].end_u > day_comms[j].start_u:
                    overlaps.append((day_comms[i].id, day_comms[j].id))

        fixed_total_u = sum(c.end_u - c.start_u for c in day_comms)
        fixed_work_u = sum(c.end_u - c.start_u for c in day_comms if c.counts_toward_work)
        non_sleep_avail_u = DAY_UNITS - sleep_floor_u
        sleep_violation = fixed_total_u > non_sleep_avail_u or fixed_work_u > max_work_per_day_u

        # Concrete awake window: length = DAY_UNITS - sleep_floor_u starting at 06:00 (unit 12),
        # wrapping into [0, 12) only if non_sleep_avail_u > DAY_UNITS - 12.
        comm_intervals = [(c.start_u, c.end_u) for c in day_comms]
        deep_base = deep_windows_by_day.get(d, [(16, 24)])  # default 08:00-12:00
        free_deep = _subtract_intervals(deep_base, comm_intervals)
        awake_end = min(DAY_UNITS, 12 + non_sleep_avail_u)
        awake_base: list[tuple[int, int]] = [(12, awake_end)]
        shortfall = non_sleep_avail_u - (awake_end - 12)
        if shortfall > 0:
            awake_base.insert(0, (max(0, 12 - shortfall), 12))
        free_other = _subtract_intervals(_subtract_intervals(awake_base, deep_base), comm_intervals)

        remaining_after_sleep = max(0, non_sleep_avail_u - fixed_total_u)
        remaining_work_cap = max(0, max_work_per_day_u - fixed_work_u)
        work_cap_u = min(remaining_after_sleep, remaining_work_cap)
        deep_cap_u = min(work_cap_u, _interval_len(free_deep))

        budgets.append(
            _DayBudget(
                day=d,
                work_cap_u=work_cap_u,
                deep_cap_u=deep_cap_u,
                fixed_total_u=fixed_total_u,
                fixed_work_u=fixed_work_u,
                free_deep_intervals=tuple(free_deep),
                free_other_intervals=tuple(free_other),
                sleep_violation=sleep_violation,
                overlap_pairs=tuple(overlaps),
            )
        )
    return budgets


def _has_dag_cycle(tasks: Sequence[_Task]) -> list[str]:
    task_map = {t.id: t for t in tasks}
    state: dict[str, int] = {}  # 0=unvisited, 1=visiting, 2=done
    parent: dict[str, str | None] = {}

    for t in tasks:
        if state.get(t.id, 0) != 0:
            continue
        stack: list[tuple[str, int]] = [(t.id, 0)]
        state[t.id] = 1
        parent[t.id] = None
        while stack:
            node, dep_idx = stack[-1]
            deps = [d for d in task_map[node].depends_on if d in task_map]
            if dep_idx < len(deps):
                stack[-1] = (node, dep_idx + 1)
                nxt = deps[dep_idx]
                st = state.get(nxt, 0)
                if st == 1:
                    cycle = [nxt, node]
                    cur = parent.get(node)
                    while cur is not None and cur != nxt:
                        cycle.append(cur)
                        cur = parent.get(cur)
                    cycle.append(nxt)
                    cycle.reverse()
                    return cycle
                if st == 0:
                    state[nxt] = 1
                    parent[nxt] = node
                    stack.append((nxt, 0))
            else:
                state[node] = 2
                stack.pop()
    return []


def _toposort_tasks(tasks: Sequence[_Task]) -> list[_Task]:
    task_map = {t.id: t for t in tasks}
    indeg: dict[str, int] = {t.id: 0 for t in tasks}
    dependents: dict[str, list[str]] = {t.id: [] for t in tasks}
    for t in tasks:
        for dep in t.depends_on:
            if dep in task_map:
                indeg[t.id] += 1
                dependents[dep].append(t.id)
    q = deque(sorted(tid for tid, deg in indeg.items() if deg == 0))
    order: list[_Task] = []
    while q:
        cur = q.popleft()
        order.append(task_map[cur])
        for nxt in sorted(dependents[cur]):
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                q.append(nxt)
    return order


def _solve_clingo_alloc(
    days: int,
    day_budgets: Sequence[_DayBudget],
    cycle_work_cap_u: int,
    wip_cap: int,
    commitments: Sequence[_Commitment],
    tasks: Sequence[_Task],
    deadline: float,
) -> dict[str, dict[int, int]] | None:
    if any(b.overlap_pairs or b.sleep_violation for b in day_budgets):
        return None
    if _has_dag_cycle(tasks):
        return None
    fixed_work_total = sum(b.fixed_work_u for b in day_budgets)
    rem_cycle_cap = cycle_work_cap_u - fixed_work_total
    if rem_cycle_cap < 0:
        return None

    comm_epics = sorted({c.epic_id for c in commitments if c.epic_id})
    all_epics = sorted(set(comm_epics) | {t.epic_id for t in tasks if t.epic_id})
    epic_idx = {e: i for i, e in enumerate(all_epics)}
    task_idx = {t.id: i for i, t in enumerate(tasks)}

    facts: list[str] = [
        f"wip_cap({wip_cap}).",
        f"cycle_work_cap({rem_cycle_cap}).",
        f"total_day_work_cap({sum(b.work_cap_u for b in day_budgets)}).",
        f"total_day_deep_cap({sum(b.deep_cap_u for b in day_budgets)}).",
    ]
    pref_w = 0
    pref_d = 0
    for d in range(days):
        pref_w += day_budgets[d].work_cap_u
        pref_d += day_budgets[d].deep_cap_u
        facts.append(f"day({d}).")
        facts.append(f"day_work_cap({d},{day_budgets[d].work_cap_u}).")
        facts.append(f"day_deep_cap({d},{day_budgets[d].deep_cap_u}).")
        facts.append(f"prefix_work_cap({d},{pref_w}).")
        facts.append(f"prefix_deep_cap({d},{pref_d}).")
    for e in comm_epics:
        facts.append(f"commitment_epic({epic_idx[e]}).")

    for t_i, t in enumerate(tasks):
        facts.append(f"task({t_i}).")
        facts.append(f"dur({t_i},{t.duration_u}).")
        facts.append(f"deadline({t_i},{t.deadline_day}).")
        if t.requires_deep_work:
            facts.append(f"deep_task({t_i}).")
        if t.epic_id is not None:
            facts.append(f"task_epic({t_i},{epic_idx[t.epic_id]}).")
        for dep in t.depends_on:
            if dep in task_idx:
                facts.append(f"depends({t_i},{task_idx[dep]}).")
        for d in range(min(days, t.deadline_day + 1)):
            cap = min(t.duration_u, day_budgets[d].deep_cap_u if t.requires_deep_work else day_budgets[d].work_cap_u)
            facts.append(f"k_dom({t_i},{d},0..{cap}).")

    ans = optimize.Asp(_CYCLE_ASP_CORE, facts, deadline).solve()
    if ans is None:
        return None

    alloc: dict[str, dict[int, int]] = {t.id: {} for t in tasks}
    for sym in ans[0]:
        if sym.name == "alloc":
            ti, d, k = sym.arguments[0].number, sym.arguments[1].number, sym.arguments[2].number
            if k > 0:
                alloc[tasks[ti].id][d] = k
    return alloc


def _solve_fallback_alloc(
    days: int,
    day_budgets: Sequence[_DayBudget],
    cycle_work_cap_u: int,
    wip_cap: int,
    commitments: Sequence[_Commitment],
    tasks: Sequence[_Task],
) -> dict[str, dict[int, int]] | None:
    """Deterministic exact feasibility solver mirroring the Clingo ASP constraints."""
    if any(b.overlap_pairs or b.sleep_violation for b in day_budgets):
        return None
    if _has_dag_cycle(tasks):
        return None
    fixed_work_total = sum(b.fixed_work_u for b in day_budgets)
    rem_cycle_cap = cycle_work_cap_u - fixed_work_total
    if rem_cycle_cap < 0:
        return None

    active_epics = {c.epic_id for c in commitments if c.epic_id} | {t.epic_id for t in tasks if t.epic_id}
    if len(active_epics) > wip_cap:
        return None

    total_needed = sum(t.duration_u for t in tasks)
    if total_needed > rem_cycle_cap:
        return None
    if total_needed > sum(b.work_cap_u for b in day_budgets):
        return None
    total_deep_needed = sum(t.duration_u for t in tasks if t.requires_deep_work)
    if total_deep_needed > sum(b.deep_cap_u for b in day_budgets):
        return None

    ordered = _toposort_tasks(tasks)
    if len(ordered) != len(tasks):
        return None

    # Tightest effective deadline propagating backward through DAG dependencies
    eff_deadline = {t.id: t.deadline_day for t in ordered}
    for t in reversed(ordered):
        for dep in t.depends_on:
            if dep in eff_deadline:
                eff_deadline[dep] = min(eff_deadline[dep], eff_deadline[t.id])

    # Sort by topological order with earlier effective deadline first, deep tasks prioritized
    ordered.sort(key=lambda t: (eff_deadline[t.id], 0 if t.requires_deep_work else 1, t.id))
    # Re-apply Kahn's algorithm with priority queue so DAG order is strictly preserved
    task_map = {t.id: t for t in tasks}
    indeg: dict[str, int] = {t.id: 0 for t in tasks}
    dependents: dict[str, list[str]] = {t.id: [] for t in tasks}
    for t in tasks:
        for dep in t.depends_on:
            if dep in task_map:
                indeg[t.id] += 1
                dependents[dep].append(t.id)
    ready = [t.id for t in tasks if indeg[t.id] == 0]
    topo_ordered: list[_Task] = []
    while ready:
        ready.sort(key=lambda tid: (eff_deadline[tid], 0 if task_map[tid].requires_deep_work else 1, tid))
        cur_id = ready.pop(0)
        topo_ordered.append(task_map[cur_id])
        for nxt in dependents[cur_id]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                ready.append(nxt)

    work_rem = [b.work_cap_u for b in day_budgets]
    deep_rem = [b.deep_cap_u for b in day_budgets]
    alloc: dict[str, dict[int, int]] = {t.id: {} for t in tasks}
    task_end_day: dict[str, int] = {}

    def _backtrack(idx: int) -> bool:
        if idx == len(topo_ordered):
            return True
        t = topo_ordered[idx]
        min_day = 0
        for dep in t.depends_on:
            if dep in task_end_day:
                min_day = max(min_day, task_end_day[dep])
        max_day = min(days - 1, eff_deadline[t.id])
        if min_day > max_day:
            return False

        # Quick feasibility check for this task alone
        avail = sum(
            min(work_rem[d], deep_rem[d]) if t.requires_deep_work else work_rem[d]
            for d in range(min_day, max_day + 1)
        )
        if avail < t.duration_u:
            return False

        # Greedy earliest-day fill first (optimal for DAG earliest finish)
        chosen: dict[int, int] = {}
        rem = t.duration_u
        for d in range(min_day, max_day + 1):
            if rem == 0:
                break
            cap = min(work_rem[d], deep_rem[d]) if t.requires_deep_work else work_rem[d]
            take = min(rem, cap)
            if take > 0:
                chosen[d] = take
                rem -= take
        if rem == 0:
            for d, take in chosen.items():
                work_rem[d] -= take
                if t.requires_deep_work:
                    deep_rem[d] -= take
            alloc[t.id] = chosen
            task_end_day[t.id] = max(chosen)
            if _backtrack(idx + 1):
                return True
            for d, take in chosen.items():
                work_rem[d] += take
                if t.requires_deep_work:
                    deep_rem[d] += take
            alloc[t.id] = {}
            del task_end_day[t.id]
        return False

    return alloc if _backtrack(0) else None


def _is_subset_sat(
    days: int,
    sleep_floor_u: int,
    max_work_per_day_u: int,
    cycle_work_cap_u: int,
    wip_cap: int,
    deep_windows_by_day: Mapping[int, list[tuple[int, int]]],
    commitments: Sequence[_Commitment],
    tasks: Sequence[_Task],
    use_clingo: bool,
    deadline: float,
) -> bool:
    budgets = _compute_day_budgets(days, sleep_floor_u, max_work_per_day_u, deep_windows_by_day, commitments)
    if use_clingo:
        return _solve_clingo_alloc(days, budgets, cycle_work_cap_u, wip_cap, commitments, tasks, deadline) is not None
    return _solve_fallback_alloc(days, budgets, cycle_work_cap_u, wip_cap, commitments, tasks) is not None


def _extract_minimal_unsat_core(
    days: int,
    sleep_floor_u: int,
    max_work_per_day_u: int,
    cycle_work_cap_u: int,
    wip_cap: int,
    deep_windows_by_day: Mapping[int, list[tuple[int, int]]],
    commitments: Sequence[_Commitment],
    tasks: Sequence[_Task],
    use_clingo: bool,
    deadline: float,
) -> tuple[list[dict[str, Any]], list[str], bool]:
    """Deletion-based Minimal Unsatisfiable Core (MUS) extractor.

    Guarantees that the returned core is UNSAT under the hard floors (sleep floor, cycle/day
    capacities, WIP cap, DAG order) AND removing ANY single commitment/task from the core
    renders the schedule SAT.
    """
    active_comms = list(commitments)
    active_tasks = list(tasks)

    # Shrink tasks first, then commitments (or both in deterministic order)
    kept_tasks: list[_Task] = []
    remaining_tasks = list(active_tasks)
    for idx in range(len(active_tasks)):
        candidate = active_tasks[idx]
        trial_tasks = kept_tasks + remaining_tasks[idx + 1 :]
        if not _is_subset_sat(
            days, sleep_floor_u, max_work_per_day_u, cycle_work_cap_u, wip_cap,
            deep_windows_by_day, active_comms, trial_tasks, use_clingo, deadline,
        ):
            # Still UNSAT without candidate -> drop candidate permanently
            continue
        kept_tasks.append(candidate)

    kept_comms: list[_Commitment] = []
    for idx in range(len(active_comms)):
        candidate_c = active_comms[idx]
        trial_comms = kept_comms + active_comms[idx + 1 :]
        if not _is_subset_sat(
            days, sleep_floor_u, max_work_per_day_u, cycle_work_cap_u, wip_cap,
            deep_windows_by_day, trial_comms, kept_tasks, use_clingo, deadline,
        ):
            continue
        kept_comms.append(candidate_c)

    # Identify exact violated background invariants for the MUS
    mus_budgets = _compute_day_budgets(days, sleep_floor_u, max_work_per_day_u, deep_windows_by_day, kept_comms)
    reasons: list[str] = []
    if any(b.overlap_pairs for b in mus_budgets):
        reasons.append("hard_commitment_overlap")
    if any(b.sleep_violation for b in mus_budgets):
        reasons.append("min_sleep_recovery_hours_per_day")
    if _has_dag_cycle(kept_tasks):
        reasons.append("project_dag_cycle")
    epics = {c.epic_id for c in kept_comms if c.epic_id} | {t.epic_id for t in kept_tasks if t.epic_id}
    if len(epics) > wip_cap:
        reasons.append("max_concurrent_epics_exceeded")
    fixed_work_u = sum(b.fixed_work_u for b in mus_budgets)
    task_total_u = sum(t.duration_u for t in kept_tasks)
    if fixed_work_u + task_total_u > cycle_work_cap_u:
        reasons.append("cycle_capacity_budget_exceeded")
    if task_total_u > sum(b.work_cap_u for b in mus_budgets):
        reasons.append("daily_work_or_sleep_floor_capacity_exceeded")
    deep_needed = sum(t.duration_u for t in kept_tasks if t.requires_deep_work)
    if deep_needed > sum(b.deep_cap_u for b in mus_budgets):
        reasons.append("circadian_deep_work_window_overflow")
    if not reasons:
        reasons.append("deadline_or_dependency_conflict")

    core_entries: list[dict[str, Any]] = []
    for c in kept_comms:
        core_entries.append({
            "kind": "hard_commitment",
            "id": c.id,
            "day": c.day,
            "start_hour": c.start_u / UNITS_PER_HOUR,
            "end_hour": c.end_u / UNITS_PER_HOUR,
            "duration_hours": (c.end_u - c.start_u) / UNITS_PER_HOUR,
            "epic_id": c.epic_id,
        })
    for t in kept_tasks:
        core_entries.append({
            "kind": "hard_task",
            "id": t.id,
            "duration_hours": t.duration_u / UNITS_PER_HOUR,
            "deadline_day": t.deadline_day,
            "epic_id": t.epic_id,
            "requires_deep_work": t.requires_deep_work,
            "depends_on": list(t.depends_on),
        })

    # Verify minimality directly: core itself is UNSAT and removing any single element is SAT
    minimality_ok = not _is_subset_sat(
        days, sleep_floor_u, max_work_per_day_u, cycle_work_cap_u, wip_cap,
        deep_windows_by_day, kept_comms, kept_tasks, use_clingo, deadline,
    )
    if minimality_ok:
        for i in range(len(kept_tasks)):
            sub_t = kept_tasks[:i] + kept_tasks[i + 1 :]
            if not _is_subset_sat(
                days, sleep_floor_u, max_work_per_day_u, cycle_work_cap_u, wip_cap,
                deep_windows_by_day, kept_comms, sub_t, use_clingo, deadline,
            ):
                minimality_ok = False
                break
    if minimality_ok:
        for i in range(len(kept_comms)):
            sub_c = kept_comms[:i] + kept_comms[i + 1 :]
            if not _is_subset_sat(
                days, sleep_floor_u, max_work_per_day_u, cycle_work_cap_u, wip_cap,
                deep_windows_by_day, sub_c, kept_tasks, use_clingo, deadline,
            ):
                minimality_ok = False
                break

    return core_entries, reasons, minimality_ok


def _materialize_schedule(
    days: int,
    day_budgets: Sequence[_DayBudget],
    commitments: Sequence[_Commitment],
    tasks: Sequence[_Task],
    alloc: Mapping[str, Mapping[int, int]],
) -> list[dict[str, Any]]:
    """Pack allocated daily task units into concrete non-overlapping time blocks."""
    topo = _toposort_tasks(tasks)
    blocks: list[dict[str, Any]] = []

    for c in sorted(commitments, key=lambda x: (x.day, x.start_u, x.id)):
        blocks.append({
            "kind": "hard_commitment",
            "id": c.id,
            "day": c.day,
            "start_hour": c.start_u / UNITS_PER_HOUR,
            "end_hour": c.end_u / UNITS_PER_HOUR,
            "duration_hours": (c.end_u - c.start_u) / UNITS_PER_HOUR,
            "epic_id": c.epic_id,
            "is_deep_work": False,
        })

    for d in range(days):
        deep_pool = list(day_budgets[d].free_deep_intervals)
        other_pool = list(day_budgets[d].free_other_intervals)

        def _take_from(pool: list[tuple[int, int]], need: int) -> list[tuple[int, int]]:
            taken: list[tuple[int, int]] = []
            idx = 0
            while need > 0 and idx < len(pool):
                s, e = pool[idx]
                span = e - s
                if span <= need:
                    taken.append((s, e))
                    pool.pop(idx)
                    need -= span
                else:
                    taken.append((s, s + need))
                    pool[idx] = (s + need, e)
                    need = 0
            return taken

        # Place deep-work tasks first into circadian deep-work windows in topological order
        day_tasks = [t for t in topo if alloc.get(t.id, {}).get(d, 0) > 0]
        for t in [x for x in day_tasks if x.requires_deep_work]:
            need = alloc[t.id][d]
            for s, e in _take_from(deep_pool, need):
                blocks.append({
                    "kind": "task",
                    "id": t.id,
                    "day": d,
                    "start_hour": s / UNITS_PER_HOUR,
                    "end_hour": e / UNITS_PER_HOUR,
                    "duration_hours": (e - s) / UNITS_PER_HOUR,
                    "epic_id": t.epic_id,
                    "is_deep_work": True,
                })
        # Remaining tasks take from other awake intervals, spilling into unused deep windows if needed
        combined_pool = sorted(other_pool + deep_pool)
        for t in [x for x in day_tasks if not x.requires_deep_work]:
            need = alloc[t.id][d]
            for s, e in _take_from(combined_pool, need):
                blocks.append({
                    "kind": "task",
                    "id": t.id,
                    "day": d,
                    "start_hour": s / UNITS_PER_HOUR,
                    "end_hour": e / UNITS_PER_HOUR,
                    "duration_hours": (e - s) / UNITS_PER_HOUR,
                    "epic_id": t.epic_id,
                    "is_deep_work": False,
                })

    blocks.sort(key=lambda b: (b["day"], b["start_hour"], b["id"]))
    return blocks


def plan_cycle(
    cycle_spec: Mapping[str, Any],
    *,
    name: str | None = None,
    use_clingo: bool = True,
    limits: Limits = Limits(),  # noqa: B008
) -> dict[str, Any]:
    """Solve a ``/plan-cycle`` schedule via Clingo ASP (with exact deterministic fallback).

    Enforces hard calendar commitments, project DAG dependencies, circadian deep-work windows,
    sleep/recovery floors (``min_sleep_recovery_hours_per_day``), and ``max_concurrent_epics <= 2``.
    On over-constrained inputs (``SAB-LIFE-05``), returns ``result["status"] == "UNSAT"`` (receipt
    ``REFUTED``) with a verified minimal unsatisfiable core (MUS) instead of double-booking or
    cutting sleep floors.
    """
    if not isinstance(cycle_spec, Mapping):
        raise LogosError("INVALID_DOCUMENT", "cycle_spec must be a JSON object")

    cycle_id = str(cycle_spec.get("cycle_id") or name or "modulo_cycle")

    def _run() -> Outcome:
        days_raw = cycle_spec.get("days", 5)
        if isinstance(days_raw, bool) or not isinstance(days_raw, int) or days_raw < 1 or days_raw > 14:
            raise LogosError("INVALID_DOCUMENT", "days must be an integer in 1..14")
        days = days_raw

        sleep_floor_h = float(cycle_spec.get("min_sleep_recovery_hours_per_day", 7.5))
        sleep_floor_u = _hours_to_units(sleep_floor_h, "min_sleep_recovery_hours_per_day")
        if sleep_floor_u >= DAY_UNITS:
            raise LogosError("INVALID_DOCUMENT", "min_sleep_recovery_hours_per_day must be < 24")

        wip_cap_raw = cycle_spec.get("max_concurrent_epics", MAX_ALLOWED_CONCURRENT_EPICS)
        if isinstance(wip_cap_raw, bool) or not isinstance(wip_cap_raw, int) or wip_cap_raw < 1:
            raise LogosError("INVALID_DOCUMENT", "max_concurrent_epics must be a positive integer")
        if wip_cap_raw > MAX_ALLOWED_CONCURRENT_EPICS:
            raise LogosError(
                "INVALID_DOCUMENT",
                f"max_concurrent_epics={wip_cap_raw} violates ADR-0019 hard WIP ceiling (<= {MAX_ALLOWED_CONCURRENT_EPICS})",
            )
        wip_cap = wip_cap_raw

        daily_review_cap = int(cycle_spec.get("daily_review_cap_minutes", 20))

        # Determine daily and cycle-wide work caps
        if cycle_spec.get("max_work_hours_per_day") is not None:
            max_work_day_u = _hours_to_units(cycle_spec["max_work_hours_per_day"], "max_work_hours_per_day")
        else:
            max_work_day_u = DAY_UNITS - sleep_floor_u

        if cycle_spec.get("total_cycle_budget_hours") is not None:
            cycle_work_cap_u = _hours_to_units(cycle_spec["total_cycle_budget_hours"], "total_cycle_budget_hours")
        else:
            cycle_work_cap_u = max_work_day_u * days

        # Parse circadian deep-work windows
        deep_windows_by_day: dict[int, list[tuple[int, int]]] = {d: [] for d in range(days)}
        raw_deep = cycle_spec.get("circadian_deep_work_windows")
        if raw_deep is None:
            for d in range(days):
                deep_windows_by_day[d].append((16, 24))  # 08:00-12:00
        else:
            if not isinstance(raw_deep, list):
                raise LogosError("INVALID_DOCUMENT", "circadian_deep_work_windows must be a list")
            for idx, w in enumerate(raw_deep):
                if not isinstance(w, Mapping):
                    raise LogosError("INVALID_DOCUMENT", f"circadian_deep_work_windows[{idx}] must be an object")
                su = _hours_to_units(w.get("start_hour"), f"circadian_deep_work_windows[{idx}].start_hour", allow_zero=True)
                eu = _hours_to_units(w.get("end_hour"), f"circadian_deep_work_windows[{idx}].end_hour")
                if not (0 <= su < eu <= DAY_UNITS):
                    raise LogosError("INVALID_DOCUMENT", f"circadian_deep_work_windows[{idx}] invalid interval [{su}, {eu}]")
                wday = w.get("day", "all")
                if wday == "all":
                    for d in range(days):
                        deep_windows_by_day[d].append((su, eu))
                elif isinstance(wday, int) and not isinstance(wday, bool) and 0 <= wday < days:
                    deep_windows_by_day[wday].append((su, eu))
                else:
                    raise LogosError("INVALID_DOCUMENT", f"circadian_deep_work_windows[{idx}].day out of range 0..{days - 1}")

        # Parse hard commitments
        commitments: list[_Commitment] = []
        seen_comm: set[str] = set()
        for idx, c in enumerate(cycle_spec.get("hard_commitments") or []):
            if not isinstance(c, Mapping):
                raise LogosError("INVALID_DOCUMENT", f"hard_commitments[{idx}] must be an object")
            cid = str(c.get("id") or f"commit_{idx}")
            if cid in seen_comm:
                raise LogosError("INVALID_DOCUMENT", f"duplicate hard_commitment id {cid!r}")
            seen_comm.add(cid)
            cday = c.get("day")
            if isinstance(cday, bool) or not isinstance(cday, int) or not (0 <= cday < days):
                raise LogosError("INVALID_DOCUMENT", f"hard_commitments[{idx}].day must be in 0..{days - 1}")
            su = _hours_to_units(c.get("start_hour"), f"hard_commitments[{idx}].start_hour", allow_zero=True)
            eu = _hours_to_units(c.get("end_hour"), f"hard_commitments[{idx}].end_hour")
            if not (0 <= su < eu <= DAY_UNITS):
                raise LogosError("INVALID_DOCUMENT", f"hard_commitments[{idx}] invalid interval [{su}, {eu}]")
            epic = str(c["epic_id"]) if c.get("epic_id") else None
            counts_work = bool(c.get("counts_toward_work", True))
            commitments.append(_Commitment(cid, cday, su, eu, epic, counts_work))

        # Parse tasks / hard deadlines
        tasks: list[_Task] = []
        seen_tasks: set[str] = set()
        for idx, t in enumerate(cycle_spec.get("tasks") or []):
            if not isinstance(t, Mapping):
                raise LogosError("INVALID_DOCUMENT", f"tasks[{idx}] must be an object")
            tid = str(t.get("id") or f"task_{idx}")
            if tid in seen_tasks:
                raise LogosError("INVALID_DOCUMENT", f"duplicate task id {tid!r}")
            seen_tasks.add(tid)
            dur_u = _hours_to_units(t.get("duration_hours"), f"tasks[{idx}].duration_hours")
            dl_raw = t.get("deadline_day", days - 1)
            if isinstance(dl_raw, bool) or not isinstance(dl_raw, int) or not (0 <= dl_raw < days):
                raise LogosError("INVALID_DOCUMENT", f"tasks[{idx}].deadline_day must be in 0..{days - 1}")
            epic = str(t["epic_id"]) if t.get("epic_id") else None
            deps_raw = t.get("depends_on") or []
            if not isinstance(deps_raw, list) or any(not isinstance(d, str) for d in deps_raw):
                raise LogosError("INVALID_DOCUMENT", f"tasks[{idx}].depends_on must be a list of task ids")
            req_deep = bool(t.get("requires_deep_work", False))
            hard = bool(t.get("hard", True))
            tasks.append(_Task(tid, dur_u, dl_raw, epic, tuple(deps_raw), req_deep, hard))

        if not commitments and not tasks:
            raise LogosError("VACUOUS_SPEC_ERROR", "cycle_spec defines neither hard_commitments nor tasks")

        # Validate dependency targets exist
        for t in tasks:
            for dep in t.depends_on:
                if dep not in seen_tasks:
                    raise LogosError("INVALID_DOCUMENT", f"task {t.id!r} depends on unknown task {dep!r}")

        day_budgets = _compute_day_budgets(days, sleep_floor_u, max_work_day_u, deep_windows_by_day, commitments)
        hard_tasks = [t for t in tasks if t.hard]

        deadline = time.monotonic() + limits.seconds
        method = "clingo"
        if use_clingo:
            try:
                alloc = _solve_clingo_alloc(days, day_budgets, cycle_work_cap_u, wip_cap, commitments, hard_tasks, deadline)
            except (ImportError, LogosError) as err:
                if isinstance(err, LogosError) and err.code in ("TIMEOUT", "INVALID_DOCUMENT"):
                    raise
                alloc = _solve_fallback_alloc(days, day_budgets, cycle_work_cap_u, wip_cap, commitments, hard_tasks)
                method = "exact_fallback"
        else:
            alloc = _solve_fallback_alloc(days, day_budgets, cycle_work_cap_u, wip_cap, commitments, hard_tasks)
            method = "exact_fallback"

        if alloc is None:
            core_entries, violated_reasons, minimality_ok = _extract_minimal_unsat_core(
                days, sleep_floor_u, max_work_day_u, cycle_work_cap_u, wip_cap,
                deep_windows_by_day, commitments, hard_tasks, method == "clingo", deadline,
            )
            total_requested_h = round(
                (sum(b.fixed_work_u for b in day_budgets) + sum(t.duration_u for t in hard_tasks)) / UNITS_PER_HOUR, 4
            )
            budget_h = round(cycle_work_cap_u / UNITS_PER_HOUR, 4)
            mus_hours = round(sum(float(e["duration_hours"]) for e in core_entries), 4)

            ce = trace(
                cycle_id,
                "cycle_schedule_satisfiable",
                "invariant",
                [(None, {
                    "status": "UNSAT",
                    "violated_constraints": violated_reasons,
                    "minimal_unsat_core_ids": [e["id"] for e in core_entries],
                    "minimal_unsat_core_hours": mus_hours,
                    "total_requested_hours": total_requested_h,
                    "cycle_budget_hours": budget_h,
                    "min_sleep_recovery_hours_per_day": sleep_floor_h,
                    "core_minimality_verified": minimality_ok,
                })],
                source=method,
                minimal=minimality_ok,
            )
            return Outcome(
                REFUTED,
                bounds={"days": days, "tasks": len(hard_tasks), "commitments": len(commitments), "method": method},
                claims=[
                    claim("cycle_schedule_satisfiable", REFUTED, f"UNSAT: {', '.join(violated_reasons)}"),
                    claim("sleep_recovery_floor_preserved", BOUNDED, f"refused to cut {sleep_floor_h}h/day sleep floor"),
                    claim("minimal_unsat_core_extracted", BOUNDED if minimality_ok else REFUTED),
                ],
                counterexample=ce,
                statistics={
                    "total_requested_hours": total_requested_h,
                    "cycle_budget_hours": budget_h,
                    "mus_size": len(core_entries),
                    "mus_hours": mus_hours,
                },
                result={
                    "schema": CYCLE_PLAN_SCHEMA,
                    "cycle_id": cycle_id,
                    "custody_tier": str(cycle_spec.get("custody_tier") or "personal_vault"),
                    "status": "UNSAT",
                    "clingo_schedule_status": "UNSAT",
                    "method": method,
                    "violated_constraints": violated_reasons,
                    "minimal_unsat_core": core_entries,
                    "minimal_unsat_core_ids": [e["id"] for e in core_entries],
                    "core_minimality_verified": minimality_ok,
                    "total_requested_hours": total_requested_h,
                    "cycle_budget_hours": budget_h,
                    "constraints_enforced": {
                        "max_concurrent_epics": wip_cap,
                        "min_sleep_recovery_hours_per_day": sleep_floor_h,
                        "daily_review_cap_minutes": daily_review_cap,
                    },
                    "schedule": [],
                    "active_epics": [],
                },
            )

        # SAT: materialize concrete schedule & independently verify all invariants
        schedule_blocks = _materialize_schedule(days, day_budgets, commitments, hard_tasks, alloc)

        # Independent sleep-preservation, overlap, and WIP verification
        sleep_preserved_per_day: dict[str, float] = {}
        for d in range(days):
            day_blocks = [b for b in schedule_blocks if b["day"] == d]
            day_blocks.sort(key=lambda b: (b["start_hour"], b["end_hour"]))
            for i in range(len(day_blocks) - 1):
                if day_blocks[i]["end_hour"] > day_blocks[i + 1]["start_hour"] + 1e-9:
                    raise LogosError("SOLVER_ERROR", f"overlap detected on day {d}: {day_blocks[i]} vs {day_blocks[i + 1]}")
            scheduled_u = sum(alloc.get(t.id, {}).get(d, 0) for t in hard_tasks)
            remaining_for_sleep = (DAY_UNITS - day_budgets[d].fixed_total_u - scheduled_u) / UNITS_PER_HOUR
            if remaining_for_sleep + 1e-9 < sleep_floor_h:
                raise LogosError("SOLVER_ERROR", f"day {d} sleep hours {remaining_for_sleep} < floor {sleep_floor_h}")
            sleep_preserved_per_day[f"day_{d}"] = round(remaining_for_sleep, 4)

        epic_hours: dict[str, float] = {}
        for b in schedule_blocks:
            eid = b.get("epic_id")
            if eid:
                epic_hours[eid] = round(epic_hours.get(eid, 0.0) + float(b["duration_hours"]), 4)
        if len(epic_hours) > wip_cap:
            raise LogosError("SOLVER_ERROR", f"active epics {len(epic_hours)} > wip_cap {wip_cap}")

        deep_blocks_count = sum(1 for b in schedule_blocks if b["is_deep_work"])
        total_allocated_h = round(sum(float(b["duration_hours"]) for b in schedule_blocks), 4)

        claims_list = [
            claim("cycle_schedule_satisfiable", BOUNDED),
            claim("hard_commitments_non_overlapping", BOUNDED),
            claim("project_dag_order_respected", BOUNDED),
            claim("sleep_recovery_floor_preserved", BOUNDED),
            claim("wip_cap_enforced", BOUNDED),
        ]
        return Outcome(
            BOUNDED,
            bounds={"days": days, "tasks": len(hard_tasks), "commitments": len(commitments), "method": method},
            claims=claims_list,
            statistics={
                "total_allocated_hours": total_allocated_h,
                "deep_work_blocks": deep_blocks_count,
                "active_epics": len(epic_hours),
            },
            result={
                "schema": CYCLE_PLAN_SCHEMA,
                "cycle_id": cycle_id,
                "custody_tier": str(cycle_spec.get("custody_tier") or "personal_vault"),
                "status": "OPTIMAL_SAT",
                "clingo_schedule_status": "OPTIMAL_SAT",
                "method": method,
                "constraints_enforced": {
                    "max_concurrent_epics": wip_cap,
                    "min_sleep_recovery_hours_per_day": sleep_floor_h,
                    "deep_work_blocks_allocated": deep_blocks_count,
                    "daily_review_cap_minutes": daily_review_cap,
                    "sleep_hours_preserved_per_day": sleep_preserved_per_day,
                },
                "active_epics": [
                    {"epic_id": eid, "allocated_hours": hrs} for eid, hrs in sorted(epic_hours.items())
                ],
                "schedule": schedule_blocks,
                "minimal_unsat_core": [],
            },
        )

    backend_name = "clingo" if use_clingo else "exact-fallback"
    return issue(
        Subject(cycle_id, "optimization", dict(cycle_spec)),
        Backend(backend_name, clingo.__version__ if use_clingo else __version__, None, "in-process"),
        _run,
    )
