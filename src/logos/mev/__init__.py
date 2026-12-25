"""Domain I v3.0 Long-Tail MEV formal verification modules (MEV-105, MEV-108, MEV-109).

Exposes:
- ``match_longtail_mev_archetypes`` / ``load_mev_facts_tsv`` (MEV-105, ``pack-longtail-mev-v1.dl``)
- ``solve_logos_envelope`` (MEV-108, canonical ``logos.envelope-v1`` Z3 feasibility bounds)
- ``prove_alpha_spec_safety`` (MEV-109, Stage 3 Z3 atomic safety prover, ``SAB-MEV-04``)
"""

from .archetypes import (
    ARCHETYPES,
    DEFAULT_LIQUIDITY_FLOOR,
    EDB_SCHEMA,
    OUTPUT_RELATIONS,
    PACK_PATH,
    load_mev_facts_tsv,
    load_pack_source,
    match_longtail_mev_archetypes,
)
from .envelope import (
    ENVELOPE_SCHEMA,
    Q64_96,
    RAY,
    U512_MAX,
    UINT256_MAX,
    WAD,
    solve_logos_envelope,
)
from .safety_prover import prove_alpha_spec_safety

__all__ = [
    "ARCHETYPES",
    "DEFAULT_LIQUIDITY_FLOOR",
    "EDB_SCHEMA",
    "ENVELOPE_SCHEMA",
    "OUTPUT_RELATIONS",
    "PACK_PATH",
    "Q64_96",
    "RAY",
    "U512_MAX",
    "UINT256_MAX",
    "WAD",
    "load_mev_facts_tsv",
    "load_pack_source",
    "match_longtail_mev_archetypes",
    "prove_alpha_spec_safety",
    "solve_logos_envelope",
]
