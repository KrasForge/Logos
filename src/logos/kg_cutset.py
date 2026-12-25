"""Lower multi-hop derivation DAGs into Clingo minimal epistemic cutsets (``logos.opt-problem-v1``).

A derivation graph combines AND-premises (every premise of a derivation step must hold) with
OR-alternatives (any step concluding a fact establishes it). Computing the antichain of minimal
assumption support sets for the target conclusion produces a hitting-set problem whose minimal
cutset is the smallest set of removable assumptions (such as primary ``origin_cluster_id`` values
or entity-merge assumptions) whose removal breaks every derivation of the target.
"""

from __future__ import annotations

from collections import defaultdict
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass
from typing import Any

from .contracts import OPT, LogosError, validate
from .runners import optimize
from .runners.process import Limits

SupportSet = frozenset[str]


@dataclass(frozen=True)
class DerivationStep:
    """One derivation hyperedge concluding ``conclusion`` from ``premises`` under ``assumptions``."""

    id: str
    conclusion: str
    premises: tuple[str, ...] = ()
    assumptions: tuple[str, ...] = ()


def _prune_subsumed(sets: Iterable[SupportSet]) -> set[SupportSet]:
    """Keep only inclusion-minimal support sets (antichain)."""
    minimal: list[SupportSet] = []
    for candidate in sorted(set(sets), key=lambda s: (len(s), sorted(s))):
        if not any(existing <= candidate for existing in minimal):
            minimal.append(candidate)
    return set(minimal)


def _combine(left: set[SupportSet], right: set[SupportSet], max_paths: int, conclusion: str) -> set[SupportSet]:
    if not left or not right:
        return set()
    product = _prune_subsumed(a | b for a in left for b in right)
    if len(product) > max_paths:
        raise LogosError("INVALID_DOCUMENT", f"more than {max_paths} minimal derivation paths for {conclusion}")
    return product


def _nonempty_str(value: Any, label: str) -> str:
    if not isinstance(value, str) or not value:
        raise LogosError("INVALID_DOCUMENT", f"{label} must be a non-empty string")
    return value


def _str_tuple(value: Any, label: str) -> tuple[str, ...]:
    if value is None:
        return ()
    if not isinstance(value, (list, tuple)) or any(not isinstance(item, str) or not item for item in value):
        raise LogosError("INVALID_DOCUMENT", f"{label} must be a sequence of non-empty strings")
    return tuple(value)


def minimal_support_sets(
    target: str,
    steps: Sequence[DerivationStep],
    *,
    origins: Iterable[str] = (),
    entity_merges: Iterable[str] = (),
    axioms: Iterable[str] = (),
    max_paths: int = optimize.MOST_ITEMS,
) -> list[list[str]]:
    """Return every inclusion-minimal assumption set that derives ``target``.

    Uses a monotone least fixed point over antichains of assumption sets, so cyclic derivation
    graphs terminate cleanly and never invent circular self-justifications.
    """
    _nonempty_str(target, "target")
    if max_paths < 1:
        raise LogosError("INVALID_DOCUMENT", "max_paths must be positive")
    origin_set = {_nonempty_str(x, "origin") for x in origins}
    merge_set = {_nonempty_str(x, "entity_merge") for x in entity_merges}
    axiom_set = {_nonempty_str(x, "axiom") for x in axioms}
    cuttable_leaves = origin_set | merge_set
    if overlap := sorted(cuttable_leaves & axiom_set):
        raise LogosError("INVALID_DOCUMENT", f"axioms cannot also be removable assumptions: {', '.join(overlap)}")

    seen_ids: set[str] = set()
    for step in steps:
        _nonempty_str(step.id, "step.id")
        _nonempty_str(step.conclusion, f"step {step.id} conclusion")
        if step.id in seen_ids:
            raise LogosError("INVALID_DOCUMENT", f"duplicate derivation step id {step.id!r}")
        seen_ids.add(step.id)
        for p in step.premises:
            _nonempty_str(p, f"step {step.id} premise")
        for a in step.assumptions:
            _nonempty_str(a, f"step {step.id} assumption")

    supports: dict[str, set[SupportSet]] = defaultdict(set)
    for leaf in cuttable_leaves:
        supports[leaf].add(frozenset((leaf,)))
    for axiom in axiom_set:
        supports[axiom].add(frozenset())

    changed = True
    while changed:
        changed = False
        for step in steps:
            if any(not supports.get(p) for p in step.premises):
                continue
            derived: set[SupportSet] = {frozenset(step.assumptions)}
            for premise in step.premises:
                derived = _combine(derived, supports[premise], max_paths, step.conclusion)
            merged = _prune_subsumed(supports[step.conclusion] | derived)
            if len(merged) > max_paths:
                raise LogosError("INVALID_DOCUMENT", f"more than {max_paths} minimal derivation paths for {step.conclusion}")
            if merged != supports[step.conclusion]:
                supports[step.conclusion] = merged
                changed = True

    return sorted((sorted(s) for s in supports.get(target, set())), key=lambda elems: (len(elems), elems))


def lower_epistemic_cutset(
    name: str,
    target: str,
    steps: Sequence[DerivationStep],
    *,
    origins: Iterable[str] = (),
    entity_merges: Iterable[str] = (),
    axioms: Iterable[str] = (),
    exact_limit: int | None = None,
    max_paths: int = optimize.MOST_ITEMS,
) -> dict[str, Any]:
    """Lower a multi-hop derivation graph into a validated ``logos.opt-problem-v1`` cutset problem."""
    _nonempty_str(name, "name")
    minimal = minimal_support_sets(
        target,
        steps,
        origins=origins,
        entity_merges=entity_merges,
        axioms=axioms,
        max_paths=max_paths,
    )
    paths = [{"id": f"derivation_{i + 1:04d}", "elements": elems} for i, elems in enumerate(minimal)]
    problem: dict[str, Any] = {
        "contract": OPT,
        "name": name,
        "kind": "cutset",
        "paths": paths,
    }
    if exact_limit is not None:
        problem["exact_limit"] = exact_limit
    return validate(problem, OPT)


def lower_derivation_dag(document: Mapping[str, Any]) -> dict[str, Any]:
    """Lower a dict-encoded derivation DAG into ``logos.opt-problem-v1`` (``kind = "cutset"``)."""
    raw_steps = document.get("steps")
    if not isinstance(raw_steps, list):
        raise LogosError("INVALID_DOCUMENT", "steps must be a list")
    steps: list[DerivationStep] = []
    for index, raw in enumerate(raw_steps):
        if not isinstance(raw, Mapping):
            raise LogosError("INVALID_DOCUMENT", f"steps[{index}] must be an object")
        steps.append(
            DerivationStep(
                id=_nonempty_str(raw.get("id"), f"steps[{index}].id"),
                conclusion=_nonempty_str(raw.get("conclusion"), f"steps[{index}].conclusion"),
                premises=_str_tuple(raw.get("premises"), f"steps[{index}].premises"),
                assumptions=_str_tuple(raw.get("assumptions"), f"steps[{index}].assumptions"),
            )
        )
    exact_limit = document.get("exact_limit")
    if exact_limit is not None and (isinstance(exact_limit, bool) or not isinstance(exact_limit, int) or exact_limit < 0):
        raise LogosError("INVALID_DOCUMENT", "exact_limit must be a non-negative integer")
    max_paths = document.get("max_paths", optimize.MOST_ITEMS)
    if isinstance(max_paths, bool) or not isinstance(max_paths, int) or max_paths < 1:
        raise LogosError("INVALID_DOCUMENT", "max_paths must be a positive integer")
    return lower_epistemic_cutset(
        _nonempty_str(document.get("name"), "name"),
        _nonempty_str(document.get("target"), "target"),
        steps,
        origins=_str_tuple(document.get("origins"), "origins"),
        entity_merges=_str_tuple(document.get("entity_merges"), "entity_merges"),
        axioms=_str_tuple(document.get("axioms"), "axioms"),
        exact_limit=exact_limit,
        max_paths=max_paths,
    )


def solve_epistemic_cutset(
    name: str,
    target: str,
    steps: Sequence[DerivationStep],
    *,
    origins: Iterable[str] = (),
    entity_merges: Iterable[str] = (),
    axioms: Iterable[str] = (),
    exact_limit: int | None = None,
    max_paths: int = optimize.MOST_ITEMS,
    limits: Limits = Limits(),  # noqa: B008
) -> dict[str, Any]:
    """Lower a derivation graph and solve its minimal epistemic cutset with Clingo."""
    problem = lower_epistemic_cutset(
        name,
        target,
        steps,
        origins=origins,
        entity_merges=entity_merges,
        axioms=axioms,
        exact_limit=exact_limit,
        max_paths=max_paths,
    )
    return optimize.run(problem, limits=limits)
