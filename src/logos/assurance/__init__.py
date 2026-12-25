"""Multi-substrate formal assurance solver seams (ADR-0015).

Exposes client-agnostic verification primitives over Logos's state-machine, Clingo, Soufflé
Datalog, and Z3 backends:

- ``check_design_model`` / ``detect_vacuous_spec`` / ``mitigation_cutset`` (BASANOS-225)
- ``load_facts_tsv`` / ``evaluate_facts_taint`` (BASANOS-227)
- ``verify_tenant_rls_queries`` (BASANOS-228)
- ``synthesize_guard_witness`` (BASANOS-239)
- ``discharge_bounded_invariant`` (BASANOS-242)
- ``solve_monitor_placement`` (BASANOS-252)
"""

from .bounded_discharge import discharge_bounded_invariant
from .design import (
    VACUOUS_SPEC_ERROR,
    check_design_model,
    detect_vacuous_spec,
    mitigation_cutset,
    solve_mitigation_cutset,
)
from .guard_witness import synthesize_guard_witness
from .monitor_placement import solve_monitor_placement
from .taint import DEFAULT_TAINT_RULES, FACT_TABLES, evaluate_facts_taint, load_facts_tsv
from .tenant_rls import verify_tenant_rls_queries

__all__ = [
    "DEFAULT_TAINT_RULES",
    "FACT_TABLES",
    "VACUOUS_SPEC_ERROR",
    "check_design_model",
    "detect_vacuous_spec",
    "discharge_bounded_invariant",
    "evaluate_facts_taint",
    "load_facts_tsv",
    "mitigation_cutset",
    "solve_mitigation_cutset",
    "solve_monitor_placement",
    "synthesize_guard_witness",
    "verify_tenant_rls_queries",
]
