"""General counterexample shrinker/minimizer for non-BFS traces and witnesses (LOGOS-INV-03 / LOGOS-008)."""

from __future__ import annotations

from collections.abc import Callable
from typing import Any

from ..contracts import COUNTEREXAMPLE, validate
from . import trace


def _rebuild(run: dict[str, Any], steps: list[dict[str, Any]], *, loop_to: int | None, minimal: bool) -> dict[str, Any]:
    pairs = [(s["action"], s["state"]) for s in steps]
    return trace(run["model"], run["property"], run["kind"], pairs,
                 source=run.get("source", "logos-shrink"), minimal=minimal, loop_to=loop_to)


def shortcut(run: dict[str, Any]) -> dict[str, Any]:
    """Semantics-preserving, solver-free shortening of a ``logos.counterexample-v1``.

    - Non-loop traces: excises repeated-state cycles ``s_i == s_j`` (``i < j``), yielding a strictly shorter valid
      path to the exact same final state.
    - Lasso (liveness) traces: excises repeated-state cycles strictly inside the stem (preserving the exact infinite
      cycle) and rolls back redundant prefix/cycle overlap where ``steps[loop_to - 1]`` matches ``steps[-1]``.
    """
    validate(run, COUNTEREXAMPLE)
    steps = list(run["steps"])
    loop_to: int | None = run.get("loop_to")
    minimal = bool(run.get("minimal", False))

    if loop_to is None:
        shortened: list[dict[str, Any]] = []
        i, n = 0, len(steps)
        while i < n:
            shortened.append(steps[i])
            state = steps[i]["state"]
            jump = i
            for j in range(n - 1, i, -1):
                if steps[j]["state"] == state:
                    jump = j
                    break
            i = jump + 1
        return _rebuild(run, shortened, loop_to=None, minimal=minimal or len(shortened) == 1)

    # Lasso trace: stem = steps[:loop_to], cycle = steps[loop_to:]
    stem_limit = max(0, min(loop_to, len(steps) - 1))
    stem: list[dict[str, Any]] = []
    i = 0
    while i < stem_limit:
        stem.append(steps[i])
        state = steps[i]["state"]
        jump = i
        for j in range(stem_limit, i, -1):
            if steps[j]["state"] == state:
                jump = j
                break
        if jump == stem_limit:
            # Stem state matches the loop entry itself: the cycle starts here.
            stem.pop()
            break
        i = jump + 1
    cycle = steps[stem_limit:]
    new_loop = len(stem)
    # Roll back identical prefix/cycle overlap: ... -> X -> (loop: Y -> ... -> X) == ... -> (loop: X -> Y -> ...)
    while new_loop > 0 and len(cycle) > 1 and stem[-1]["state"] == cycle[-1]["state"] and stem[-1]["action"] == cycle[-1]["action"]:
        cycle = [stem.pop(), *cycle[:-1]]
        new_loop -= 1
    combined = [*stem, *cycle]
    return _rebuild(run, combined, loop_to=new_loop, minimal=minimal)


def _ddmin(items: list[Any], keep: Callable[[list[Any]], bool]) -> tuple[list[Any], int]:
    """Classic 1-minimal delta debugging over ``items``; returns ``(minimized, runs)``."""
    runs = 0
    current = list(items)
    if not current:
        return current, runs
    runs += 1
    if keep([]):
        return [], runs
    n = 2
    while len(current) > 1:
        size = -(-len(current) // n)
        parts = [current[i : i + size] for i in range(0, len(current), size)]
        candidates = (parts if n == 2 else []) + [[x for j, p in enumerate(parts) if j != i for x in p] for i in range(len(parts))]
        hit = None
        for cand in candidates:
            if len(cand) >= len(current):
                continue
            runs += 1
            if keep(cand):
                hit = cand
                break
        if hit is not None:
            n = 2 if len(hit) <= size else max(2, n - 1)
            current = hit
        elif size == 1:
            break
        else:
            n = min(len(current), n * 2)
    return current, runs


def minimize(run: dict[str, Any], check: Callable[[dict[str, Any]], bool] | None = None) -> tuple[dict[str, Any], dict[str, int]]:
    """Shrink a counterexample, optionally using an oracle ``check(candidate) -> bool``.

    Without ``check``, performs semantics-preserving structural shortcutting (0 oracle runs).
    With ``check``:
    - Single-step witness/relation traces: delta-debugs the witness state's keys.
    - Non-loop multi-step traces: delta-debugs transition steps after the initial state.
    - Lasso/liveness traces: delta-debugs stem steps, then cycle steps after the loop anchor.
    Returns ``(minimized_counterexample, {"from": ..., "to": ..., "runs": ...})``.
    """
    validate(run, COUNTEREXAMPLE)
    shortened = shortcut(run)
    if check is None:
        return shortened, {"from": len(run["steps"]), "to": len(shortened["steps"]), "runs": 0}

    steps = list(shortened["steps"])
    loop_to: int | None = shortened.get("loop_to")

    # Single-step witness (Z3, Lean, Datalog): minimize witness state keys.
    if len(steps) == 1 and loop_to is None:
        state = steps[0]["state"]
        keys = list(state.keys())
        orig = len(keys)

        def keeps_keys(subset: list[str]) -> bool:
            cand_step = {**steps[0], "state": {k: state[k] for k in subset}}
            return bool(check(_rebuild(shortened, [cand_step], loop_to=None, minimal=False)))

        kept, runs = _ddmin(keys, keeps_keys)
        final_step = {**steps[0], "state": {k: state[k] for k in kept}}
        return _rebuild(shortened, [final_step], loop_to=None, minimal=True), {"from": orig, "to": len(kept), "runs": runs}

    # Non-loop multi-step trace: keep initial state, ddmin transition steps.
    if loop_to is None:
        orig = len(run["steps"])
        head = steps[0]

        def keeps_tail(tail: list[dict[str, Any]]) -> bool:
            return bool(check(_rebuild(shortened, [head, *tail], loop_to=None, minimal=False)))

        kept_tail, runs = _ddmin(steps[1:], keeps_tail)
        result = _rebuild(shortened, [head, *kept_tail], loop_to=None, minimal=True)
        return result, {"from": orig, "to": len(result["steps"]), "runs": runs}

    # Lasso trace: ddmin stem after initial state, then ddmin cycle after loop entry.
    orig = len(run["steps"])
    runs = 0
    stem = steps[:loop_to]
    cycle = steps[loop_to:]

    if len(stem) > 1:
        head = stem[0]

        def keeps_stem(mid: list[dict[str, Any]]) -> bool:
            cand_stem = [head, *mid]
            return bool(check(_rebuild(shortened, [*cand_stem, *cycle], loop_to=len(cand_stem), minimal=False)))

        kept_mid, r1 = _ddmin(stem[1:], keeps_stem)
        stem = [head, *kept_mid]
        runs += r1
    if len(stem) == 1:
        runs += 1
        no_stem_cycle = [{**cycle[0], "action": None}, *cycle[1:]]
        if check(_rebuild(shortened, no_stem_cycle, loop_to=0, minimal=False)):
            stem = []
            cycle = no_stem_cycle

    if len(cycle) > 1:
        anchor = cycle[0]

        def keeps_cycle(rest: list[dict[str, Any]]) -> bool:
            cand_cycle = [anchor, *rest]
            return bool(check(_rebuild(shortened, [*stem, *cand_cycle], loop_to=len(stem), minimal=False)))

        kept_rest, r2 = _ddmin(cycle[1:], keeps_cycle)
        cycle = [anchor, *kept_rest]
        runs += r2

    result = _rebuild(shortened, [*stem, *cycle], loop_to=len(stem), minimal=True)
    return result, {"from": orig, "to": len(result["steps"]), "runs": runs}
