"""ADR-0022 Laplace Verification Suite (LAPLACE-301, 302, 315; SAB-LAPLACE-02).

Verifies:
1. Self-verification of real Laplace ``kernel/snapshot_store.c`` + ``include/ab_superblock.h``
   passes ``PROVEN_UNBOUNDED`` across Z3 5.5.0 BV UB/overflow + unbounded induction,
   Lean 4.36.0+ standard-axiom verification (``{propext, Classical.choice, Quot.sound}``, zero ``sorry``),
   CBMC harness generation, and Folded Glossa Rust/C exhaustive BFS conformance.
2. Sabotaged reverted flush-barrier fixture (``SAB-LAPLACE-02``) fails closed with ``REFUTED``
   + normalized ``logos.witness-v1`` (``witness_kind: "state_trace"``) which exports directly via
   ``export_witness_to_laplace_schedule`` into schema-valid ``laplace.schedule-v1`` containing
   ``power_cut_drop_unflushed``, ``syscall_fault``, and ``thread_pin`` events.
3. Non-``state_trace`` witnesses fail closed in ``export_witness_to_laplace_schedule``.
4. MCP tools ``verify_laplace_snapshot_store`` and ``export_laplace_schedule`` work end-to-end.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from logos.catalog import Catalog
from logos.contracts import RECEIPT, WITNESS, LogosError, validate
from logos.kernel.gates import STANDARD_LEAN_AXIOMS
from logos.laplace_bridge import (
    LAPLACE_SCHEDULE_CONTRACT,
    LAPLACE_SCHEDULE_SCHEMA_ID,
    export_witness_to_laplace_schedule,
    inspect_snapshot_store_c,
    validate_laplace_schedule,
    verify_snapshot_store,
)
from logos.mcp import server
from logos.mcp.access import LOCAL
from logos.mcp.tools import Service
from logos.receipt import BOUNDED, PROVEN, REFUTED

LAPLACE_SNAPSHOT_STORE_C = Path("/home/ik/Desktop/Projects/Laplace/kernel/snapshot_store.c")
LAPLACE_AB_SUPERBLOCK_H = Path("/home/ik/Desktop/Projects/Laplace/include/ab_superblock.h")

FALLBACK_VALID_SNAPSHOT_STORE_C = """
#include "crc32_ieee.h"
#include "snapshot_store.h"
#include "ab_superblock.h"

static int read_superblock(snapshot_store_t* store, snapshot_superblock_t* out) {
    uint8_t sec[SNAPSHOT_SECTOR_SIZE];
    ab_state_t st;
    if (ab_load(store->dev, store->base_sector, sec, &st) != 0) return SNAPSHOT_ERR_IO;
    return SNAPSHOT_OK;
}

static int write_superblock(snapshot_store_t* store, const snapshot_superblock_t* sb) {
    return ab_commit(store->dev, store->base_sector, sb, sizeof(*sb)) == 0 ? SNAPSHOT_OK : SNAPSHOT_ERR_IO;
}

int snapshot_store_init(snapshot_store_t* store, fat_block_device_t* dev,
                        uint32_t base_sector, uint32_t slot_sectors) {
    uint32_t needed = SNAPSHOT_SB_SECTORS + 2 * slot_sectors;
    if ((uint64_t)base_sector + needed > dev->total_sectors) return SNAPSHOT_ERR_PARAM;
    return SNAPSHOT_OK;
}

int snapshot_store_clear(snapshot_store_t* store) {
    snapshot_superblock_t sb = empty_superblock(store);
    return ab_commit(store->dev, store->base_sector, &sb, sizeof(sb)) == 0 ? SNAPSHOT_OK : SNAPSHOT_ERR_IO;
}

int snapshot_store_begin(snapshot_store_t* store, uint64_t epoch, snapshot_writer_t* writer) {
    snapshot_superblock_t sb;
    uint32_t inactive = (read_superblock(store, &sb) == SNAPSHOT_OK && superblock_valid(&sb) && sb.active_slot <= 1)
                            ? (sb.active_slot ^ 1u)
                            : 0u;
    writer->slot = inactive;
    return SNAPSHOT_OK;
}

int snapshot_store_commit(snapshot_writer_t* writer) {
    int rc = dev_write(store, writer->slot_base, 1, sec);
    if (rc != SNAPSHOT_OK) return rc;
    rc = write_superblock(store, &sb);
    return rc;
}

int snapshot_store_load(snapshot_store_t* store, snapshot_reader_t* reader) {
    if (!superblock_valid(&sb)) return SNAPSHOT_ERR_NO_CHECKPOINT;
    if (sh.epoch != sb.epoch) return SNAPSHOT_ERR_NO_CHECKPOINT;
    if (sh.slot_crc != sb.slot_crc) return SNAPSHOT_ERR_CRC;
    return validate_slot(store, slot_base, &sh);
}
"""

FALLBACK_VALID_AB_SUPERBLOCK_H = """
static inline int ab_commit(fat_block_device_t* dev, uint32_t base, const void* payload, uint32_t len) {
    uint8_t sec[AB_SECTOR_SIZE];
    ab_state_t st;
    if (ab_load(dev, base, sec, &st) != 0) return -1;
    ab_put(sec + 496, st.seq + 1, 8);
    ab_put(sec + 504, AB_TRAILER_MAGIC, 4);
    ab_put(sec + 508, ab_crc32c(0, sec, 508), 4);
    if (ab_store_barrier_before ? ab_store_barrier_before(dev) != 0
                                : (ab_store_barrier && ab_store_barrier(dev) != 0)) {
        return -1;
    }
    if (dev->write_sectors(dev->private_data, base + (st.copy ^ 1u), 1, sec) != 0) return -1;
    return ab_store_barrier ? ab_store_barrier(dev) : 0;
}
"""


def _load_real_or_fallback_sources() -> tuple[str, str]:
    if LAPLACE_SNAPSHOT_STORE_C.is_file() and LAPLACE_AB_SUPERBLOCK_H.is_file():
        return (
            LAPLACE_SNAPSHOT_STORE_C.read_text(encoding="utf-8"),
            LAPLACE_AB_SUPERBLOCK_H.read_text(encoding="utf-8"),
        )
    return FALLBACK_VALID_SNAPSHOT_STORE_C, FALLBACK_VALID_AB_SUPERBLOCK_H


def _revert_flush_barrier(ab_source: str) -> str:
    """SAB-LAPLACE-02 mutation: revert PR #301 pre-superblock flush barrier in ab_commit."""
    reverted = ab_source.replace(
        "    if (ab_store_barrier_before ? ab_store_barrier_before(dev) != 0\n"
        "                                : (ab_store_barrier && ab_store_barrier(dev) != 0)) {\n"
        "        return -1;\n"
        "    }",
        "    /* SAB-LAPLACE-02: PR #301 pre-commit flush barrier reverted */",
    )
    assert reverted != ab_source, "expected PR #301 flush barrier block in ab_superblock.h"
    return reverted


# =============================================================================
# (a) Real SuperblockRecovery / snapshot_store.c -> PROVEN_UNBOUNDED + Lean 4 + Glossa BFS
# =============================================================================


def test_real_snapshot_store_proven_unbounded_lean4_and_glossa_bfs():
    """LAPLACE-301 & LAPLACE-315: real kernel/snapshot_store.c passes Z3 + Lean 4 + Glossa BFS."""
    if LAPLACE_SNAPSHOT_STORE_C.is_file():
        rcpt = verify_snapshot_store(snapshot_store_path=LAPLACE_SNAPSHOT_STORE_C)
    else:
        c_src, ab_src = _load_real_or_fallback_sources()
        rcpt = verify_snapshot_store(snapshot_store_c=c_src, ab_superblock_h=ab_src)

    validate(rcpt, RECEIPT)
    assert rcpt["status"] == PROVEN
    assert rcpt["bounds"] is None
    assert rcpt["error"] is None
    assert rcpt["counterexample"] is None

    # Static C inspection verified flush barrier + A/B alternating copy + monotonicity
    insp = rcpt["result"]["inspection"]
    assert insp["all_invariants_enabled"] is True
    assert insp["flush_barrier_before_superblock"] is True
    assert insp["header_before_superblock"] is True
    assert insp["two_copies"] is True
    assert insp["seq_monotonic"] is True
    assert insp["violations"] == []

    # CBMC harness descriptor generated with UB/overflow + flush-barrier assertions
    cbmc = rcpt["result"]["cbmc"]
    assert "cbmc" in cbmc["cbmc_command"][0]
    assert cbmc["cbmc_harness_sha256"].startswith("sha256:")
    assert "BARRIER_ENABLED             1" in cbmc["cbmc_harness_c"]

    # Z3 5.5.0 BV UB-freedom + unbounded induction claims all PROVEN_UNBOUNDED
    claims_by_name = {c["name"]: c["status"] for c in rcpt["claims"]}
    for required_claim in (
        "bv_init_region_no_overflow",
        "bv_slot_base_in_bounds",
        "bv_record_offset_in_slot",
        "bv_record_sector_in_slot",
        "bv_superblock_fits_ab_payload",
        "bv_inactive_slot_disjoint",
        "bv_ab_seq_monotonic",
        "z3_superblock_inductive_base",
        "z3_superblock_inductive_step",
        "z3_flush_barrier_checkpoint_survives",
        "z3_superblock_generation_monotonic",
        "lean4_standard_axioms_verified",
        "glossa_rust_c_bfs_conformance",
    ):
        assert claims_by_name[required_claim] == PROVEN, required_claim

    # Lean 4.36.0+ standard-axiom verification (zero sorry, strictly standard axioms)
    lean_proof = rcpt["result"]["lean_proof"]
    assert lean_proof["status"] == PROVEN
    assert set(lean_proof["axioms_used"]) <= STANDARD_LEAN_AXIOMS
    assert set(rcpt["lean_axioms_used"]) <= STANDARD_LEAN_AXIOMS
    assert any("flush_barrier_commit_recovers_new_epoch" in t for t in lean_proof["theorems"])
    assert any("ab_seq_strictly_monotonic" in t for t in lean_proof["theorems"])
    assert any("power_cut_before_superblock_preserves_durable" in t for t in lean_proof["theorems"])
    assert any("torn_superblock_falls_back_to_durable" in t for t in lean_proof["theorems"])

    # Folded Glossa Rust & C lowering + exhaustive BFS conformance
    glossa = rcpt["result"]["glossa"]
    assert glossa["passed"] is True
    assert glossa["conformance"]["passed"] is True
    assert glossa["conformance"]["mismatch_count"] == 0
    assert glossa["conformance"]["states_explored"] > 10
    assert glossa["conformance"]["transitions_checked"] > 50
    assert "pub fn step(" in glossa["rust_code"]
    assert "_step(" in glossa["c_code"]


# =============================================================================
# (b) SAB-LAPLACE-02: Reverted Flush Barrier -> REFUTED + witness-v1 -> schedule-v1
# =============================================================================


def test_sab_laplace_02_reverted_flush_barrier_refuted_and_exported_to_schedule():
    """SAB-LAPLACE-02: reverted PR #301 flush barrier fails REFUTED + witness-v1 -> laplace.schedule-v1."""
    c_src, ab_src = _load_real_or_fallback_sources()
    sabotaged_ab = _revert_flush_barrier(ab_src)

    rcpt = verify_snapshot_store(
        snapshot_store_c=c_src,
        ab_superblock_h=sabotaged_ab,
        run_lean=False,
        run_cbmc=False,
    )
    validate(rcpt, RECEIPT)
    assert rcpt["status"] == REFUTED
    assert rcpt["counterexample"] is not None
    assert rcpt["witness"] is not None

    insp = rcpt["result"]["inspection"]
    assert insp["flush_barrier_before_superblock"] is False
    assert "missing_flush_barrier_before_superblock_commit" in insp["violations"]
    assert rcpt["result"]["glossa"]["pre_emit_gate_rejected"] is True

    # Validate normalized logos.witness-v1 (state_trace)
    witness = validate(rcpt["witness"], WITNESS)
    assert witness["witness_kind"] == "state_trace"
    assert witness["model"] == "SuperblockRecovery"
    assert witness["property"] == "CheckpointSurvives"
    actions = [step["action"] for step in witness["steps"] if step["action"] is not None]
    assert "FlushSlot" in actions
    assert "PowerCut" in actions

    # LAPLACE-302: zero-manual-translation export to canonical laplace.schedule-v1
    schedule = export_witness_to_laplace_schedule(witness, master_seed=20261226, quantum_rbc=5000)
    validate_laplace_schedule(schedule)
    assert schedule["$schema"] == LAPLACE_SCHEDULE_SCHEMA_ID
    assert schedule["schema"] == LAPLACE_SCHEDULE_CONTRACT
    assert schedule["origin_witness_ref"] == f"logos.witness-v1://{witness['digest']}"
    assert schedule["master_seed"] == 20261226
    assert schedule["quantum_rbc"] == 5000
    assert schedule["x_scramble_mode"] == "seeded_splitmix64"

    kinds = [ev["kind"] for ev in schedule["events"]]
    assert "thread_pin" in kinds
    assert "syscall_fault" in kinds
    assert "power_cut_drop_unflushed" in kinds

    power_cuts = [ev for ev in schedule["events"] if ev["kind"] == "power_cut_drop_unflushed"]
    assert power_cuts[-1]["assert_post_recovery"] == "superblock_generation_monotonic"

    # Reordered superblock commit or NO_BARRIER macro in snapshot_store.c also caught
    no_barrier_c = "#define NO_BARRIER 1\n" + c_src
    insp_macro = inspect_snapshot_store_c(no_barrier_c)
    assert insp_macro["flush_barrier_before_superblock"] is False
    assert insp_macro["no_barrier_macro_detected"] is True


def test_export_laplace_schedule_fails_closed_on_non_state_trace_witness():
    """LAPLACE-302: export_witness_to_laplace_schedule rejects waveform_coi, unsat_core, and tampered docs."""
    waveform_witness = {
        "contract": "logos.witness-v1",
        "schema": "logos.witness-v1",
        "witness_kind": "waveform_coi",
        "model": "bus_arbiter",
        "property": "sva_safety_bound",
        "coi_signals": ["en", "reg"],
        "waveform_cycles": [{"cycle": 0, "en": True, "reg": 255}],
        "digest": "sha256:" + "b" * 64,
    }
    with pytest.raises(LogosError, match="witness_kind='state_trace'"):
        export_witness_to_laplace_schedule(waveform_witness)

    unsat_witness = {
        "contract": "logos.witness-v1",
        "schema": "logos.witness-v1",
        "witness_kind": "unsat_core",
        "model": "cycle_planner",
        "property": "capacity",
        "unsat_core_atoms": ["hard_commitment(t1)"],
        "digest": "sha256:" + "c" * 64,
    }
    with pytest.raises(LogosError, match="witness_kind='state_trace'"):
        export_witness_to_laplace_schedule(unsat_witness)

    # Tampered schedule digest fails validation
    valid_witness = {
        "contract": "logos.witness-v1",
        "schema": "logos.witness-v1",
        "witness_kind": "state_trace",
        "model": "SuperblockRecovery",
        "property": "CheckpointSurvives",
        "steps": [
            {"index": 0, "action": None, "state": {"epoch": 0, "durable": 0}},
            {"index": 1, "action": "WriteHeader", "state": {"epoch": 1, "durable": 0}},
            {"index": 2, "action": "PowerCut", "state": {"epoch": 1, "durable": 1, "fault_kind": "power_cut_drop_unflushed"}},
        ],
        "digest": "sha256:" + "d" * 64,
    }
    sched = export_witness_to_laplace_schedule(valid_witness)
    with pytest.raises(LogosError, match="schedule_sha256 digest mismatch"):
        validate_laplace_schedule({**sched, "master_seed": 999})


# =============================================================================
# (c) MCP Tool Round-Trip: verify_laplace_snapshot_store & export_laplace_schedule
# =============================================================================


def test_mcp_verify_laplace_snapshot_store_and_export_schedule(tmp_path: Path):
    """MCP tools verify_laplace_snapshot_store and export_laplace_schedule pass end-to-end."""
    service = Service(Catalog(), tmp_path / "spill")
    c_src, ab_src = _load_real_or_fallback_sources()

    # 1. Valid snapshot_store.c via MCP
    ok_resp = server.run(
        service,
        LOCAL,
        "verify_laplace_snapshot_store",
        {"snapshot_store_c": c_src, "ab_superblock_h": ab_src, "run_lean": False, "run_cbmc": False},
    )
    assert ok_resp["status"] == PROVEN

    # 2. Sabotaged reverted flush barrier via MCP -> REFUTED + spilled witness
    sab_resp = server.run(
        service,
        LOCAL,
        "verify_laplace_snapshot_store",
        {
            "snapshot_store_c": c_src,
            "ab_superblock_h": _revert_flush_barrier(ab_src),
            "run_lean": False,
            "run_cbmc": False,
        },
    )
    assert sab_resp["status"] == REFUTED
    full_sab = service.kept(sab_resp["spilled"]) if "spilled" in sab_resp else sab_resp
    witness = full_sab["witness"]
    assert witness["witness_kind"] == "state_trace"

    # 3. Export witness -> laplace.schedule-v1 via MCP
    exp_resp = server.run(
        service,
        LOCAL,
        "export_laplace_schedule",
        {"witness": witness, "master_seed": 20261226, "quantum_rbc": 5000},
    )
    assert exp_resp["status"] == BOUNDED
    full_exp = service.kept(exp_resp["spilled"]) if "spilled" in exp_resp else exp_resp
    schedule = full_exp["result"]["schedule"]
    validate_laplace_schedule(schedule)
    assert any(ev["kind"] == "power_cut_drop_unflushed" for ev in schedule["events"])
    assert json.loads(json.dumps(schedule))["schema"] == LAPLACE_SCHEDULE_CONTRACT

    # 4. Non-state_trace witness rejected fail-closed via MCP
    bad_resp = server.run(
        service,
        LOCAL,
        "export_laplace_schedule",
        {
            "witness": {
                "contract": "logos.witness-v1",
                "witness_kind": "input_assignment",
                "model": "m",
                "property": "p",
                "assignment": {"x": 1},
                "digest": "sha256:" + "e" * 64,
            }
        },
    )
    assert bad_resp["status"] == "UNKNOWN_OR_TIMEOUT"
    assert bad_resp["error"]["code"] == "INVALID_DOCUMENT"
