"""Domain IV Hardware, EDA & Physical Verification solvers (ADR-0018).

Exposes:
- ``evaluate_hw_security`` / ``load_hw_facts_tsv`` (``MORPHE-104``, ``pack-hw-security-v1.dl``, ``SAB-HW-02``, ``SAB-HW-04``)
- ``solve_switching_envelope`` (``MORPHE-110``, canonical ``logos.envelope-v1`` Z3 burst envelope)
- ``verify_power_tree`` (``MORPHE-112``, Clingo ASP rail sequencing & IO voltage compatibility solver)
"""

from .power_tree import verify_power_tree
from .security import (
    DEFAULT_MIN_TROJAN_FANIN,
    DEFAULT_MIN_TROJAN_RARE_BITS,
    EDB_SCHEMA,
    OUTPUT_RELATIONS,
    PACK_PATH,
    evaluate_hw_security,
    load_hw_facts_tsv,
    load_hw_security_pack,
)
from .switching_envelope import (
    CHORA_PHYSICS_TEMPLATE,
    HW_ENVELOPE_SCHEMA,
    solve_switching_envelope,
)

__all__ = [
    "CHORA_PHYSICS_TEMPLATE",
    "DEFAULT_MIN_TROJAN_FANIN",
    "DEFAULT_MIN_TROJAN_RARE_BITS",
    "EDB_SCHEMA",
    "HW_ENVELOPE_SCHEMA",
    "OUTPUT_RELATIONS",
    "PACK_PATH",
    "evaluate_hw_security",
    "load_hw_facts_tsv",
    "load_hw_security_pack",
    "solve_switching_envelope",
    "verify_power_tree",
]
