"""ADR-0022 Self-Verification of Laplace ``kernel/snapshot_store.c`` (LAPLACE-301, 315; SAB-LAPLACE-02).

Combines three formal verification pillars over Laplace's on-disk snapshot store
(``kernel/snapshot_store.c`` + ``include/ab_superblock.h``):
1. **CBMC Harness & Z3 5.5.0 Bit-Vector Proof**:
   - Generates a bounded UB/overflow CBMC C99 harness (executing ``cbmc`` when installed)
   - Proves 32/64-bit bit-vector arithmetic/bounds safety + unbounded ``SuperblockRecovery``
     flush-barrier & superblock generation monotonicity induction in Z3 5.5.0 (``PROVEN_UNBOUNDED``),
     or refutes sabotaged reverted-barrier fixtures with ``REFUTED`` + ``logos.witness-v1``
     (``state_trace``) for ``SAB-LAPLACE-02``.
2. **Lean 4.36.0+ Pure Functional Model & Standard-Axiom Gate**:
   - Generates a sorry-free, custom-axiom-free Lean 4 model of alternating A/B superblock recovery
     and verifies it via ``check_lean_proof`` permitting strictly
     ``{propext, Classical.choice, Quot.sound}``.
3. **Folded Glossa Transition Conformance Harness**:
   - Lowers ``SuperblockRecovery`` into Rust and C99 transition guard kernels via
     ``logos.lower.glossa.emit_model`` and runs exhaustive BFS conformance checking.
"""

from __future__ import annotations

import re
import shutil
import tempfile
from collections.abc import Mapping
from pathlib import Path
from typing import Any

import z3

from .. import __version__
from ..contracts import LogosError, digest
from ..counterexample import trace
from ..kernel.gates import STANDARD_LEAN_AXIOMS, check_lean_proof, counterexample_to_witness_v1
from ..kernel.sandbox import bindings_sha256, compute_solver_digests, effective_sandbox_mode, run_hermetic
from ..lower.glossa import emit_model, run_exhaustive_bfs_conformance
from ..receipt import BOUNDED, PROVEN, REFUTED, Backend, Outcome, Subject, claim, issue
from ..runners.process import LONG, Limits

# =============================================================================
# 1. Static C Inspection of kernel/snapshot_store.c & include/ab_superblock.h
# =============================================================================

_NO_BARRIER_RE = re.compile(r"^\s*#\s*define\s+NO_BARRIER\b", re.M)
_BARRIER_CALL_RE = re.compile(
    r"\b(?:ab_store_barrier_before|ab_store_barrier|snapshot_flush_barrier|blk_flush|fsync|fdatasync)\s*\("
)


def _strip_c_comments(source: str) -> str:
    no_block = re.sub(r"/\*.*?\*/", " ", source, flags=re.S)
    return re.sub(r"//[^\n]*", "", no_block)


def _extract_c_function_body(clean_c: str, func_name: str) -> str | None:
    pattern = re.compile(rf"\b{re.escape(func_name)}\s*\([^;{{}}]*\)\s*\{{", re.S)
    match = pattern.search(clean_c)
    if match is None:
        return None
    depth = 1
    idx = match.end()
    while idx < len(clean_c) and depth > 0:
        ch = clean_c[idx]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
        idx += 1
    return clean_c[match.end() : max(match.end(), idx - 1)]


def inspect_snapshot_store_c(
    snapshot_store_c: str,
    ab_superblock_h: str | None = None,
    *,
    barrier_enabled: bool | None = None,
    two_copies: bool | None = None,
    clear_commits: bool | None = None,
) -> dict[str, Any]:
    """Inspect ``kernel/snapshot_store.c`` (and optional ``include/ab_superblock.h``) invariants."""
    clean_c = _strip_c_comments(snapshot_store_c)
    clean_ab = _strip_c_comments(ab_superblock_h) if ab_superblock_h is not None else None

    includes_ab_superblock = bool(re.search(r'#\s*include\s+"ab_superblock\.h"', clean_c))
    no_barrier_macro = bool(_NO_BARRIER_RE.search(clean_c)) or (
        clean_ab is not None and bool(_NO_BARRIER_RE.search(clean_ab))
    )

    begin_body = _extract_c_function_body(clean_c, "snapshot_store_begin") or ""
    commit_body = _extract_c_function_body(clean_c, "snapshot_store_commit") or ""
    clear_body = _extract_c_function_body(clean_c, "snapshot_store_clear") or ""
    load_body = _extract_c_function_body(clean_c, "snapshot_store_load") or ""
    init_body = _extract_c_function_body(clean_c, "snapshot_store_init") or ""
    write_sb_body = _extract_c_function_body(clean_c, "write_superblock") or ""
    read_sb_body = _extract_c_function_body(clean_c, "read_superblock") or ""
    stub_barrier_body = _extract_c_function_body(clean_c, "ab_store_barrier")

    uses_ab_commit = "ab_commit(" in write_sb_body or "ab_commit(" in commit_body
    uses_ab_load = "ab_load(" in read_sb_body or "ab_load(" in load_body
    alternates_inactive_slot = bool(re.search(r"active_slot\s*\^\s*1u?|1u?\s*-\s*sb\.active_slot", begin_body))

    # In snapshot_store_commit: slot header sector write MUST precede superblock commit.
    header_write_pos = commit_body.find("writer->slot_base")
    sb_write_match = re.search(r"\b(?:write_superblock|ab_commit)\s*\(", commit_body)
    sb_write_pos = sb_write_match.start() if sb_write_match else -1
    header_before_superblock = header_write_pos >= 0 and sb_write_pos > header_write_pos

    detected_clear_commits = "ab_commit(" in clear_body or "write_superblock(" in clear_body
    load_validates_crc_and_epoch = (
        "superblock_valid(" in load_body
        and "sh.epoch != sb.epoch" in load_body
        and "sh.slot_crc != sb.slot_crc" in load_body
        and "validate_slot(" in load_body
    )
    overflow_checked_init = bool(re.search(r"\(\s*uint64_t\s*\)\s*base_sector\s*\+\s*needed", init_body))

    # Inspect stubbed no-op barrier inside snapshot_store.c itself
    barrier_stubbed_noop = False
    if stub_barrier_body is not None:
        compact_stub = re.sub(r"\s+", " ", stub_barrier_body).strip()
        if re.fullmatch(r"(?:\(\s*void\s*\)\s*\w+\s*;\s*)?return\s+0\s*;", compact_stub):
            barrier_stubbed_noop = True

    # Inspect flush-before-superblock-commit barrier ordering
    detected_two_copies = includes_ab_superblock and uses_ab_commit
    detected_seq_monotonic = includes_ab_superblock and uses_ab_commit
    post_commit_barrier = False

    if clean_ab is not None:
        ab_commit_body = _extract_c_function_body(clean_ab, "ab_commit") or ""
        ab_write_match = re.search(r"dev->write_sectors\s*\(", ab_commit_body)
        ab_write_pos = ab_write_match.start() if ab_write_match else -1
        pre_barriers = [m.start() for m in _BARRIER_CALL_RE.finditer(ab_commit_body) if ab_write_pos >= 0 and m.start() < ab_write_pos]
        post_barriers = [m.start() for m in _BARRIER_CALL_RE.finditer(ab_commit_body) if ab_write_pos >= 0 and m.start() > ab_write_pos]
        ab_has_pre_barrier = len(pre_barriers) > 0
        post_commit_barrier = len(post_barriers) > 0
        detected_two_copies = bool(re.search(r"base\s*\+\s*\(\s*st\.copy\s*\^\s*1u?\s*\)", ab_commit_body))
        detected_seq_monotonic = bool(re.search(r"st\.seq\s*\+\s*1", ab_commit_body))
        detected_barrier = (
            not no_barrier_macro
            and not barrier_stubbed_noop
            and header_before_superblock
            and uses_ab_commit
            and ab_has_pre_barrier
        )
    else:
        # Inspect snapshot_store.c standalone: either delegates to PR#301 ab_commit, or
        # calls an explicit flush barrier between slot_base write and superblock write.
        between = commit_body[header_write_pos:sb_write_pos] if header_before_superblock else ""
        explicit_inline_barrier = bool(_BARRIER_CALL_RE.search(between) or _BARRIER_CALL_RE.search(write_sb_body))
        detected_barrier = (
            not no_barrier_macro
            and not barrier_stubbed_noop
            and header_before_superblock
            and ((includes_ab_superblock and uses_ab_commit) or explicit_inline_barrier)
        )
        post_commit_barrier = detected_barrier

    eff_barrier = detected_barrier if barrier_enabled is None else bool(barrier_enabled)
    eff_two_copies = detected_two_copies if two_copies is None else bool(two_copies)
    eff_clear_commits = detected_clear_commits if clear_commits is None else bool(clear_commits)

    violations: list[str] = []
    if not eff_barrier:
        violations.append("missing_flush_barrier_before_superblock_commit")
    if not header_before_superblock:
        violations.append("superblock_written_before_slot_header")
    if not eff_two_copies:
        violations.append("single_copy_superblock_overwrite_risk")
    if not eff_clear_commits:
        violations.append("clear_erases_superblock_without_commit")
    if not detected_seq_monotonic:
        violations.append("superblock_sequence_not_monotonic")
    if not alternates_inactive_slot:
        violations.append("active_slot_not_preserved_on_begin")
    if not load_validates_crc_and_epoch:
        violations.append("snapshot_store_load_missing_crc_or_epoch_check")

    return {
        "includes_ab_superblock": includes_ab_superblock,
        "uses_ab_commit": uses_ab_commit,
        "uses_ab_load": uses_ab_load,
        "alternates_inactive_slot": alternates_inactive_slot,
        "header_before_superblock": header_before_superblock,
        "flush_barrier_before_superblock": eff_barrier,
        "post_commit_barrier": post_commit_barrier,
        "two_copies": eff_two_copies,
        "clear_commits": eff_clear_commits,
        "seq_monotonic": detected_seq_monotonic,
        "load_validates_crc_and_epoch": load_validates_crc_and_epoch,
        "overflow_checked_init": overflow_checked_init,
        "no_barrier_macro_detected": no_barrier_macro,
        "barrier_stubbed_noop": barrier_stubbed_noop,
        "all_invariants_enabled": (
            eff_barrier
            and header_before_superblock
            and eff_two_copies
            and eff_clear_commits
            and detected_seq_monotonic
            and alternates_inactive_slot
            and load_validates_crc_and_epoch
        ),
        "violations": violations,
    }


# =============================================================================
# 2. CBMC Bounded UB / Overflow Harness Generator
# =============================================================================


def generate_cbmc_harness(inspection: Mapping[str, Any]) -> dict[str, Any]:
    """Generate a C99 CBMC bounded UB/overflow & flush-barrier harness for ``snapshot_store.c``."""
    barrier_flag = 1 if inspection["flush_barrier_before_superblock"] else 0
    two_copies_flag = 1 if inspection["two_copies"] else 0
    header_first_flag = 1 if inspection["header_before_superblock"] else 0

    harness_c = f"""/* Auto-generated by Logos ADR-0022 (LAPLACE-301/315) CBMC harness for kernel/snapshot_store.c */
#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define SNAPSHOT_SECTOR_SIZE        512u
#define SNAPSHOT_PAGE_SIZE          4096u
#define SNAPSHOT_SB_SECTORS         2u
#define SNAPSHOT_SECTORS_PER_PAGE   (SNAPSHOT_PAGE_SIZE / SNAPSHOT_SECTOR_SIZE)
#define SNAPSHOT_SECTORS_PER_RECORD (1u + SNAPSHOT_SECTORS_PER_PAGE)
#define AB_PAYLOAD_MAX              (SNAPSHOT_SECTOR_SIZE - 16u)
#define BARRIER_ENABLED             {barrier_flag}
#define TWO_COPIES_ENABLED          {two_copies_flag}
#define HEADER_BEFORE_SUPERBLOCK    {header_first_flag}

typedef struct {{
    uint64_t magic;
    uint32_t version;
    uint32_t active_slot;
    uint64_t epoch;
    uint32_t slot_crc;
    uint32_t kernel_version;
    uint32_t superblock_crc;
}} snapshot_superblock_t;

#ifdef CBMC
uint32_t nondet_u32(void);
uint64_t nondet_u64(void);
bool nondet_bool(void);
#else
static uint32_t nondet_u32(void) {{ return 16u; }}
static uint64_t nondet_u64(void) {{ return 1024u; }}
static bool nondet_bool(void) {{ return true; }}
#endif

static uint32_t slot_base_sector(uint32_t base_sector, uint32_t slot_sectors, uint32_t slot) {{
    return base_sector + SNAPSHOT_SB_SECTORS + slot * slot_sectors;
}}

static uint32_t record_sector(uint32_t slot_base, uint32_t index) {{
    return slot_base + 1u + index * SNAPSHOT_SECTORS_PER_RECORD;
}}

int main(void) {{
    uint32_t base_sector = nondet_u32();
    uint32_t slot_sectors = nondet_u32();
    uint64_t total_sectors = nondet_u64();
    uint32_t active_slot = nondet_u32();
    uint64_t seq = nondet_u64();

    /* Layout & ABI static bounds */
    assert(sizeof(snapshot_superblock_t) <= AB_PAYLOAD_MAX);
    assert(offsetof(snapshot_superblock_t, superblock_crc) < SNAPSHOT_SECTOR_SIZE);

    /* snapshot_store_init bounds & overflow checks */
    if (slot_sectors < 1u + SNAPSHOT_SECTORS_PER_RECORD || slot_sectors > 0x3FFFFFFFu) return 0;
    uint32_t needed = SNAPSHOT_SB_SECTORS + 2u * slot_sectors;
    if ((uint64_t)base_sector + (uint64_t)needed > total_sectors) return 0;
    if ((uint64_t)base_sector + (uint64_t)needed > 0xFFFFFFFFULL) return 0;

    uint32_t max_records = (slot_sectors - 1u) / SNAPSHOT_SECTORS_PER_RECORD;
    if (active_slot > 1u) return 0;
    uint32_t inactive_slot = active_slot ^ 1u;
    assert(inactive_slot != active_slot);
    assert(inactive_slot <= 1u);

    uint32_t sbase = slot_base_sector(base_sector, slot_sectors, inactive_slot);
    assert((uint64_t)sbase + (uint64_t)slot_sectors <= total_sectors);

    uint32_t rec_idx = nondet_u32();
    if (rec_idx < max_records) {{
        uint32_t rsec = record_sector(sbase, rec_idx);
        assert(rsec >= sbase + 1u);
        assert((uint64_t)rsec + (uint64_t)SNAPSHOT_SECTORS_PER_RECORD <= (uint64_t)sbase + (uint64_t)slot_sectors);
    }}

    /* ab_commit monotonic sequence & pre-superblock flush-barrier ordering */
    if (seq < UINT64_MAX) {{
        uint64_t next_seq = seq + 1ULL;
        assert(next_seq > seq);
    }}
    bool slot_flushed = (HEADER_BEFORE_SUPERBLOCK != 0) && (BARRIER_ENABLED != 0);
    bool copy_alternates = (TWO_COPIES_ENABLED != 0);
    bool power_cut_after_super_evict = nondet_bool();
    if (power_cut_after_super_evict) {{
        assert(slot_flushed);
        assert(copy_alternates);
    }}
    return 0;
}}
"""
    cmd = [
        "cbmc",
        "--bounds-check",
        "--pointer-check",
        "--signed-overflow-check",
        "--unsigned-overflow-check",
        "--undefined-shift-check",
        "--unwind",
        "4",
        "snapshot_store_cbmc_harness.c",
    ]
    return {
        "cbmc_harness_c": harness_c,
        "cbmc_harness_sha256": digest(harness_c.encode("utf-8")),
        "cbmc_command": cmd,
        "ub_checks": [
            "bounds_check",
            "pointer_check",
            "signed_overflow_check",
            "unsigned_overflow_check",
            "undefined_shift_check",
            "flush_before_superblock_commit",
            "ab_sequence_monotonicity",
        ],
    }


def _execute_cbmc_if_installed(harness_desc: Mapping[str, Any], limits: Limits) -> dict[str, Any]:
    cbmc_bin = shutil.which("cbmc")
    if not cbmc_bin:
        return {
            **harness_desc,
            "cbmc_available": False,
            "cbmc_executed": False,
            "cbmc_passed": None,
        }
    with tempfile.TemporaryDirectory(prefix="logos-cbmc-") as tmp:
        work = Path(tmp)
        src = work / "snapshot_store_cbmc_harness.c"
        src.write_text(str(harness_desc["cbmc_harness_c"]), encoding="utf-8")
        cmd = [cbmc_bin, *list(harness_desc["cbmc_command"])[1:]]
        done = run_hermetic(cmd, work, limits)
        return {
            **harness_desc,
            "cbmc_available": True,
            "cbmc_executed": True,
            "cbmc_passed": done.returncode == 0,
            "cbmc_exit_code": done.returncode,
            "cbmc_tail": (done.stdout + done.stderr)[-800:],
        }


# =============================================================================
# 3. Deterministic Symbolic Z3 5.5.0 Bit-Vector & SuperblockRecovery Proof
# =============================================================================

_PC_IDLE = 0
_PC_DATA = 1
_PC_HEADER = 2
_PC_BARRIER = 3
_PC_SUPER = 4
_PC_QUIESCE = 5
_PC_OFF = 6

_PC_NAMES = {
    _PC_IDLE: "idle",
    _PC_DATA: "data",
    _PC_HEADER: "header",
    _PC_BARRIER: "barrier",
    _PC_SUPER: "super",
    _PC_QUIESCE: "quiesce",
    _PC_OFF: "off",
}


def _prove_bv_ub_safety_z3() -> tuple[bool, list[dict[str, Any]]]:
    """Prove 32/64-bit bit-vector overflow & bounds freedom for ``snapshot_store.c`` in Z3 5.5.0."""
    checks: list[tuple[str, Any]] = []

    base = z3.BitVec("base_sector", 32)
    slot_sec = z3.BitVec("slot_sectors", 32)
    total = z3.BitVec("total_sectors", 64)
    slot = z3.BitVec("slot", 32)
    rec_idx = z3.BitVec("rec_idx", 32)
    seq = z3.BitVec("seq", 64)
    copy = z3.BitVec("copy", 32)

    base64 = z3.ZeroExt(32, base)
    slot_sec64 = z3.ZeroExt(32, slot_sec)
    # 2 * slot_sectors is shift-left by 1 (linear in QF_BV, zero non-linear multiplier blowup)
    needed64 = z3.BitVecVal(2, 64) + (slot_sec64 << 1)
    needed32 = z3.BitVecVal(2, 32) + (slot_sec << 1)
    init_pre = z3.And(
        z3.UGE(slot_sec, z3.BitVecVal(10, 32)),
        z3.ULE(slot_sec, z3.BitVecVal(0x3FFFFFFF, 32)),
        z3.ULE(base64 + needed64, total),
        z3.ULE(base64 + needed64, z3.BitVecVal(0xFFFFFFFF, 64)),
    )

    # 1. No uint32 overflow in needed = 2 + 2 * slot_sectors
    checks.append((
        "bv_init_region_no_overflow",
        z3.And(init_pre, z3.ZeroExt(32, needed32) != needed64),
    ))

    # 2. slot_base_sector(slot) + slot_sectors <= total_sectors without uint32 wrap
    # For slot in {0, 1}, slot * slot_sectors == If(slot == 0, 0, slot_sectors)
    slot_off32 = z3.If(slot == z3.BitVecVal(0, 32), z3.BitVecVal(0, 32), slot_sec)
    slot_off64 = z3.If(slot == z3.BitVecVal(0, 32), z3.BitVecVal(0, 64), slot_sec64)
    sbase32 = base + z3.BitVecVal(2, 32) + slot_off32
    sbase64 = base64 + z3.BitVecVal(2, 64) + slot_off64
    checks.append((
        "bv_slot_base_in_bounds",
        z3.And(
            init_pre,
            z3.ULE(slot, z3.BitVecVal(1, 32)),
            z3.Or(
                z3.ZeroExt(32, sbase32) != sbase64,
                z3.UGT(sbase64 + slot_sec64, total),
            ),
        ),
    ))

    # 3a. record_sector offset inside slot: 1 + 9 * rec_idx + 9 <= slot_sectors without uint32 overflow
    # Exact Euclidean division equivalence: rec_idx < (slot_sec - 1) / 9  <=>  9 * (rec_idx + 1) <= slot_sec - 1
    rec9 = z3.BitVecVal(9, 32) * rec_idx
    checks.append((
        "bv_record_offset_in_slot",
        z3.And(
            z3.UGE(slot_sec, z3.BitVecVal(10, 32)),
            z3.ULE(slot_sec, z3.BitVecVal(0x3FFFFFFF, 32)),
            z3.ULE(rec_idx, z3.BitVecVal(0x0FFFFFFF, 32)),
            z3.BVAddNoOverflow(rec9, z3.BitVecVal(9, 32), False),
            z3.ULE(rec9 + z3.BitVecVal(9, 32), slot_sec - z3.BitVecVal(1, 32)),
            z3.Or(
                z3.Not(z3.BVMulNoOverflow(z3.BitVecVal(9, 32), rec_idx, False)),
                z3.Not(z3.BVAddNoOverflow(z3.BitVecVal(1, 32), rec9, False)),
                z3.Not(z3.BVAddNoOverflow(z3.BitVecVal(1, 32) + rec9, z3.BitVecVal(9, 32), False)),
                z3.UGT(z3.BitVecVal(1, 32) + rec9 + z3.BitVecVal(9, 32), slot_sec),
            ),
        ),
    ))

    # 3b. Compositional slot-base + record-offset bounds (no uint32 wrap & <= total_sectors)
    offset_in_slot = z3.BitVec("offset_in_slot", 32)
    sbase = z3.BitVec("sbase", 32)
    checks.append((
        "bv_record_sector_in_slot",
        z3.And(
            z3.BVAddNoOverflow(sbase, slot_sec, False),
            z3.ULE(z3.ZeroExt(32, sbase + slot_sec), total),
            z3.BVAddNoOverflow(offset_in_slot, z3.BitVecVal(9, 32), False),
            z3.ULE(offset_in_slot + z3.BitVecVal(9, 32), slot_sec),
            z3.Or(
                z3.Not(z3.BVAddNoOverflow(sbase, offset_in_slot, False)),
                z3.Not(z3.BVAddNoOverflow(sbase + offset_in_slot, z3.BitVecVal(9, 32), False)),
                z3.UGT(sbase + offset_in_slot + z3.BitVecVal(9, 32), sbase + slot_sec),
                z3.UGT(z3.ZeroExt(32, sbase + offset_in_slot + z3.BitVecVal(9, 32)), total),
            ),
        ),
    ))

    # 4. Superblock struct fits AB_PAYLOAD_MAX (36 <= 496) & crc offset < 512
    sb_size = z3.BitVecVal(36, 32)
    ab_max = z3.BitVecVal(496, 32)
    crc_off = z3.BitVecVal(32, 32)
    checks.append((
        "bv_superblock_fits_ab_payload",
        z3.Or(z3.UGT(sb_size, ab_max), z3.UGE(crc_off, z3.BitVecVal(512, 32))),
    ))

    # 5. Inactive slot XOR 1 is always disjoint from active slot in {0, 1}
    inactive = slot ^ z3.BitVecVal(1, 32)
    checks.append((
        "bv_inactive_slot_disjoint",
        z3.And(
            z3.ULE(slot, z3.BitVecVal(1, 32)),
            z3.Or(inactive == slot, z3.UGT(inactive, z3.BitVecVal(1, 32))),
        ),
    ))

    # 6. ab_commit sequence monotonicity & copy alternation
    alt_copy = copy ^ z3.BitVecVal(1, 32)
    checks.append((
        "bv_ab_seq_monotonic",
        z3.And(
            z3.ULT(seq, z3.BitVecVal((1 << 64) - 1, 64)),
            z3.ULE(copy, z3.BitVecVal(1, 32)),
            z3.Or(
                z3.ULE(seq + z3.BitVecVal(1, 64), seq),
                alt_copy == copy,
                z3.UGT(alt_copy, z3.BitVecVal(1, 32)),
            ),
        ),
    ))

    claims_out: list[dict[str, Any]] = []
    all_ok = True
    for cname, bad_formula in checks:
        solver = z3.Solver()
        solver.set("timeout", 2000)
        solver.add(bad_formula)
        res = solver.check()
        if res == z3.unsat:
            claims_out.append(claim(cname, PROVEN))
        else:
            all_ok = False
            claims_out.append(claim(cname, REFUTED, f"Z3 found BV counterexample for {cname}"))
    return all_ok, claims_out


def _make_state_vars(tag: str) -> dict[str, Any]:
    """Create unbounded integer (QF_LIA) state variables for ``SuperblockRecovery``."""
    return {
        "d_sa_e": z3.Int(f"d_sa_e_{tag}"),
        "d_sa_s": z3.Int(f"d_sa_s_{tag}"),
        "d_sb_e": z3.Int(f"d_sb_e_{tag}"),
        "d_sb_s": z3.Int(f"d_sb_s_{tag}"),
        "d_h0": z3.Int(f"d_h0_{tag}"),
        "d_d0": z3.Int(f"d_d0_{tag}"),
        "d_h1": z3.Int(f"d_h1_{tag}"),
        "d_d1": z3.Int(f"d_d1_{tag}"),
        "c_sa_e": z3.Int(f"c_sa_e_{tag}"),
        "c_sa_s": z3.Int(f"c_sa_s_{tag}"),
        "c_sb_e": z3.Int(f"c_sb_e_{tag}"),
        "c_sb_s": z3.Int(f"c_sb_s_{tag}"),
        "c_h0": z3.Int(f"c_h0_{tag}"),
        "c_d0": z3.Int(f"c_d0_{tag}"),
        "c_h1": z3.Int(f"c_h1_{tag}"),
        "c_d1": z3.Int(f"c_d1_{tag}"),
        "pc": z3.Int(f"pc_{tag}"),
        "epoch": z3.Int(f"epoch_{tag}"),
        "slot": z3.Int(f"slot_{tag}"),
        "durable": z3.Int(f"durable_{tag}"),
        "floor": z3.Int(f"floor_{tag}"),
    }


def _bv(val: int) -> Any:
    return z3.IntVal(val)


def _load_expr(st: Mapping[str, Any]) -> Any:
    """Exact symbolic ``Load`` function matching ``SuperblockRecovery.tla`` & ``snapshot_store_load``."""
    a_wins = st["d_sa_e"] > st["d_sb_e"]
    sb_e = z3.If(a_wins, st["d_sa_e"], st["d_sb_e"])
    sb_s = z3.If(a_wins, st["d_sa_s"], st["d_sb_s"])
    slot0_ok = z3.And(sb_s == _bv(0), st["d_h0"] == sb_e, st["d_d0"] == sb_e)
    slot1_ok = z3.And(sb_s == _bv(1), st["d_h1"] == sb_e, st["d_d1"] == sb_e)
    return z3.If(z3.And(sb_e > _bv(0), z3.Or(slot0_ok, slot1_ok)), sb_e, _bv(0))


def _seen_super(st: Mapping[str, Any]) -> tuple[Any, Any, Any, Any]:
    """Return ``(f_sa_e, f_sa_s, f_sb_e, f_sb_s)`` after conceptual cache flush."""
    f_sa_e = z3.If(st["c_sa_e"] != _bv(0), st["c_sa_e"], st["d_sa_e"])
    f_sa_s = z3.If(st["c_sa_e"] != _bv(0), st["c_sa_s"], st["d_sa_s"])
    f_sb_e = z3.If(st["c_sb_e"] != _bv(0), st["c_sb_e"], st["d_sb_e"])
    f_sb_s = z3.If(st["c_sb_e"] != _bv(0), st["c_sb_s"], st["d_sb_s"])
    return f_sa_e, f_sa_s, f_sb_e, f_sb_s


def _unchanged(s: Mapping[str, Any], sp: Mapping[str, Any], skip: set[str]) -> list[Any]:
    return [sp[k] == s[k] for k in s if k not in skip]


def _init_pred(s: Mapping[str, Any]) -> Any:
    return z3.And(*[v == _bv(0) for v in s.values()])


def _safety_pred(s: Mapping[str, Any]) -> Any:
    ld = _load_expr(s)
    checkpoint_survives = z3.Implies(s["pc"] == _bv(_PC_OFF), ld >= s["durable"])
    never_older = z3.Implies(z3.And(s["pc"] == _bv(_PC_OFF), ld != _bv(0)), ld >= s["floor"])
    never_mixed = z3.Implies(z3.And(s["pc"] == _bv(_PC_OFF), ld != _bv(0)), ld <= s["epoch"])
    return z3.And(checkpoint_survives, never_older, never_mixed)


def _step_relations(
    s: Mapping[str, Any],
    sp: Mapping[str, Any],
    *,
    barrier: bool,
    two_copies: bool,
    clear_commits: bool,
    header_before_super: bool,
) -> list[tuple[str, Any]]:
    """Build exact symbolic transition relations for ``SuperblockRecovery`` (unbounded QF_LIA)."""
    f_sa_e, f_sa_s, f_sb_e, f_sb_s = _seen_super(s)
    f_a_wins = f_sa_e > f_sb_e
    cur_f_e = z3.If(f_a_wins, f_sa_e, f_sb_e)
    cur_f_s = z3.If(f_a_wins, f_sa_s, f_sb_s)

    f_h0 = z3.If(s["c_h0"] != _bv(0), s["c_h0"], s["d_h0"])
    f_d0 = z3.If(s["c_d0"] != _bv(0), s["c_d0"], s["d_d0"])
    f_h1 = z3.If(s["c_h1"] != _bv(0), s["c_h1"], s["d_h1"])
    f_d1 = z3.If(s["c_d1"] != _bv(0), s["c_d1"], s["d_d1"])

    empty_cache = [
        sp["c_sa_e"] == _bv(0),
        sp["c_sa_s"] == _bv(0),
        sp["c_sb_e"] == _bv(0),
        sp["c_sb_s"] == _bv(0),
        sp["c_h0"] == _bv(0),
        sp["c_d0"] == _bv(0),
        sp["c_h1"] == _bv(0),
        sp["c_d1"] == _bv(0),
    ]
    flush_all_disk = [
        sp["d_sa_e"] == f_sa_e,
        sp["d_sa_s"] == f_sa_s,
        sp["d_sb_e"] == f_sb_e,
        sp["d_sb_s"] == f_sb_s,
        sp["d_h0"] == f_h0,
        sp["d_d0"] == f_d0,
        sp["d_h1"] == f_h1,
        sp["d_d1"] == f_d1,
        *empty_cache,
    ]

    # Begin
    next_slot = z3.If(z3.Or(cur_f_e == _bv(0), cur_f_s == _bv(2)), _bv(0), _bv(1) - cur_f_s)
    t_begin = z3.And(
        s["pc"] == _bv(_PC_IDLE),
        sp["epoch"] == s["epoch"] + _bv(1),
        sp["slot"] == next_slot,
        sp["pc"] == _bv(_PC_DATA),
        *_unchanged(s, sp, {"epoch", "slot", "pc"}),
    )

    # Clear
    if clear_commits:
        t_clear = z3.And(
            s["pc"] == _bv(_PC_IDLE),
            sp["epoch"] == s["epoch"] + _bv(1),
            sp["slot"] == _bv(2),
            sp["durable"] == _bv(0),
            sp["pc"] == _bv(_PC_BARRIER),
            *_unchanged(s, sp, {"epoch", "slot", "durable", "pc"}),
        )
    else:
        t_clear = z3.And(
            s["pc"] == _bv(_PC_IDLE),
            sp["epoch"] == s["epoch"] + _bv(1),
            sp["slot"] == _bv(2),
            sp["durable"] == _bv(0),
            sp["floor"] == s["epoch"] + _bv(1),
            sp["pc"] == _bv(_PC_IDLE),
            sp["d_sa_e"] == z3.If(f_a_wins, _bv(0), f_sa_e),
            sp["d_sa_s"] == z3.If(f_a_wins, _bv(0), f_sa_s),
            sp["d_sb_e"] == z3.If(f_a_wins, f_sb_e, _bv(0)),
            sp["d_sb_s"] == z3.If(f_a_wins, f_sb_s, _bv(0)),
            sp["d_h0"] == f_h0,
            sp["d_d0"] == f_d0,
            sp["d_h1"] == f_h1,
            sp["d_d1"] == f_d1,
            *empty_cache,
        )

    # WriteData
    t_write_data = z3.And(
        s["pc"] == _bv(_PC_DATA),
        sp["c_d0"] == z3.If(s["slot"] == _bv(0), s["epoch"], s["c_d0"]),
        sp["c_d1"] == z3.If(s["slot"] == _bv(1), s["epoch"], s["c_d1"]),
        sp["pc"] == _bv(_PC_HEADER),
        *_unchanged(s, sp, {"c_d0", "c_d1", "pc"}),
    )

    # WriteHeader (if header_before_super is False, skips header write and jumps directly to super!)
    if header_before_super:
        t_write_header = z3.And(
            s["pc"] == _bv(_PC_HEADER),
            sp["c_h0"] == z3.If(s["slot"] == _bv(0), s["epoch"], s["c_h0"]),
            sp["c_h1"] == z3.If(s["slot"] == _bv(1), s["epoch"], s["c_h1"]),
            sp["pc"] == _bv(_PC_BARRIER),
            *_unchanged(s, sp, {"c_h0", "c_h1", "pc"}),
        )
    else:
        t_write_header = z3.And(
            s["pc"] == _bv(_PC_HEADER),
            sp["pc"] == _bv(_PC_SUPER),
            *_unchanged(s, sp, {"pc"}),
        )

    # FlushSlot (PR #301 flush barrier before superblock write!)
    if barrier:
        t_flush = z3.And(
            s["pc"] == _bv(_PC_BARRIER),
            sp["pc"] == _bv(_PC_SUPER),
            *flush_all_disk,
            *_unchanged(
                s,
                sp,
                {
                    "pc",
                    "d_sa_e", "d_sa_s", "d_sb_e", "d_sb_s", "d_h0", "d_d0", "d_h1", "d_d1",
                    "c_sa_e", "c_sa_s", "c_sb_e", "c_sb_s", "c_h0", "c_d0", "c_h1", "c_d1",
                },
            ),
        )
    else:
        t_flush = z3.And(
            s["pc"] == _bv(_PC_BARRIER),
            sp["pc"] == _bv(_PC_SUPER),
            *_unchanged(s, sp, {"pc"}),
        )

    # WriteSuper
    write_b = z3.And(z3.BoolVal(two_copies), f_a_wins)
    t_write_super = z3.And(
        s["pc"] == _bv(_PC_SUPER),
        sp["pc"] == _bv(_PC_QUIESCE),
        sp["c_sb_e"] == z3.If(write_b, s["epoch"], s["c_sb_e"]),
        sp["c_sb_s"] == z3.If(write_b, s["slot"], s["c_sb_s"]),
        sp["c_sa_e"] == z3.If(write_b, s["c_sa_e"], s["epoch"]),
        sp["c_sa_s"] == z3.If(write_b, s["c_sa_s"], s["slot"]),
        *_unchanged(s, sp, {"pc", "c_sa_e", "c_sa_s", "c_sb_e", "c_sb_s"}),
    )

    # Quiesce (post-commit barrier)
    t_quiesce = z3.And(
        s["pc"] == _bv(_PC_QUIESCE),
        sp["pc"] == _bv(_PC_IDLE),
        sp["durable"] == z3.If(s["slot"] == _bv(2), _bv(0), s["epoch"]),
        sp["floor"] == s["epoch"],
        *flush_all_disk,
        sp["epoch"] == s["epoch"],
        sp["slot"] == s["slot"],
    )

    # Evict (drive reorders write cache and puts one cached sector onto platter)
    evict_sa = z3.And(
        s["c_sa_e"] != _bv(0),
        sp["d_sa_e"] == s["c_sa_e"],
        sp["d_sa_s"] == s["c_sa_s"],
        sp["c_sa_e"] == _bv(0),
        sp["c_sa_s"] == _bv(0),
        *_unchanged(s, sp, {"d_sa_e", "d_sa_s", "c_sa_e", "c_sa_s"}),
    )
    evict_sb = z3.And(
        s["c_sb_e"] != _bv(0),
        sp["d_sb_e"] == s["c_sb_e"],
        sp["d_sb_s"] == s["c_sb_s"],
        sp["c_sb_e"] == _bv(0),
        sp["c_sb_s"] == _bv(0),
        *_unchanged(s, sp, {"d_sb_e", "d_sb_s", "c_sb_e", "c_sb_s"}),
    )
    evict_h0 = z3.And(
        s["c_h0"] != _bv(0),
        sp["d_h0"] == s["c_h0"],
        sp["c_h0"] == _bv(0),
        *_unchanged(s, sp, {"d_h0", "c_h0"}),
    )
    evict_d0 = z3.And(
        s["c_d0"] != _bv(0),
        sp["d_d0"] == s["c_d0"],
        sp["c_d0"] == _bv(0),
        *_unchanged(s, sp, {"d_d0", "c_d0"}),
    )
    evict_h1 = z3.And(
        s["c_h1"] != _bv(0),
        sp["d_h1"] == s["c_h1"],
        sp["c_h1"] == _bv(0),
        *_unchanged(s, sp, {"d_h1", "c_h1"}),
    )
    evict_d1 = z3.And(
        s["c_d1"] != _bv(0),
        sp["d_d1"] == s["c_d1"],
        sp["c_d1"] == _bv(0),
        *_unchanged(s, sp, {"d_d1", "c_d1"}),
    )

    # PowerCut (drop all volatile cache; optionally tear a pending superblock sector)
    pc_clean = z3.And(
        s["pc"] != _bv(_PC_OFF),
        sp["pc"] == _bv(_PC_OFF),
        *empty_cache,
        *_unchanged(s, sp, {"pc", "c_sa_e", "c_sa_s", "c_sb_e", "c_sb_s", "c_h0", "c_d0", "c_h1", "c_d1"}),
    )
    pc_tear_sa = z3.And(
        s["pc"] != _bv(_PC_OFF),
        s["c_sa_e"] != _bv(0),
        sp["pc"] == _bv(_PC_OFF),
        sp["d_sa_e"] == _bv(0),
        sp["d_sa_s"] == _bv(0),
        *empty_cache,
        *_unchanged(
            s, sp, {"pc", "d_sa_e", "d_sa_s", "c_sa_e", "c_sa_s", "c_sb_e", "c_sb_s", "c_h0", "c_d0", "c_h1", "c_d1"}
        ),
    )
    pc_tear_sb = z3.And(
        s["pc"] != _bv(_PC_OFF),
        s["c_sb_e"] != _bv(0),
        sp["pc"] == _bv(_PC_OFF),
        sp["d_sb_e"] == _bv(0),
        sp["d_sb_s"] == _bv(0),
        *empty_cache,
        *_unchanged(
            s, sp, {"pc", "d_sb_e", "d_sb_s", "c_sa_e", "c_sa_s", "c_sb_e", "c_sb_s", "c_h0", "c_d0", "c_h1", "c_d1"}
        ),
    )
    t_power_cut = z3.Or(pc_clean, pc_tear_sa, pc_tear_sb)

    # Reboot
    cur_d_e = z3.If(s["d_sa_e"] > s["d_sb_e"], s["d_sa_e"], s["d_sb_e"])
    t_reboot = z3.And(
        s["pc"] == _bv(_PC_OFF),
        sp["pc"] == _bv(_PC_IDLE),
        sp["durable"] == _load_expr(s),
        sp["floor"] == z3.If(cur_d_e > s["floor"], cur_d_e, s["floor"]),
        *_unchanged(s, sp, {"pc", "durable", "floor"}),
    )

    return [
        ("Begin", t_begin),
        ("Clear", t_clear),
        ("WriteData", t_write_data),
        ("WriteHeader", t_write_header),
        ("FlushSlot", t_flush),
        ("WriteSuper", t_write_super),
        ("Quiesce", t_quiesce),
        ("Evict_superA", evict_sa),
        ("Evict_superB", evict_sb),
        ("Evict_header0", evict_h0),
        ("Evict_data0", evict_d0),
        ("Evict_header1", evict_h1),
        ("Evict_data1", evict_d1),
        ("PowerCut", t_power_cut),
        ("Reboot", t_reboot),
    ]


def _inductive_invariant(s: Mapping[str, Any]) -> Any:
    """Strengthened unbounded inductive invariant for ``SuperblockRecovery`` (QF_LIA)."""
    a_wins = s["d_sa_e"] > s["d_sb_e"]
    cur_e = z3.If(a_wins, s["d_sa_e"], s["d_sb_e"])
    cur_s = z3.If(a_wins, s["d_sa_s"], s["d_sb_s"])

    f_h0 = z3.If(s["c_h0"] != _bv(0), s["c_h0"], s["d_h0"])
    f_d0 = z3.If(s["c_d0"] != _bv(0), s["c_d0"], s["d_d0"])
    f_h1 = z3.If(s["c_h1"] != _bv(0), s["c_h1"], s["d_h1"])
    f_d1 = z3.If(s["c_d1"] != _bv(0), s["c_d1"], s["d_d1"])

    def slot_valid_on_disk(ep: Any, sl: Any) -> Any:
        return z3.And(
            z3.Implies(sl == _bv(0), z3.And(s["d_h0"] == ep, s["d_d0"] == ep)),
            z3.Implies(sl == _bv(1), z3.And(s["d_h1"] == ep, s["d_d1"] == ep)),
        )

    def slot_valid_in_seen(ep: Any, sl: Any) -> Any:
        return z3.And(
            z3.Implies(sl == _bv(0), z3.And(f_h0 == ep, f_d0 == ep)),
            z3.Implies(sl == _bv(1), z3.And(f_h1 == ep, f_d1 == ep)),
        )

    all_cache_empty = z3.And(
        s["c_sa_e"] == _bv(0), s["c_sb_e"] == _bv(0),
        s["c_h0"] == _bv(0), s["c_d0"] == _bv(0),
        s["c_h1"] == _bv(0), s["c_d1"] == _bv(0),
    )
    super_cache_empty = z3.And(s["c_sa_e"] == _bv(0), s["c_sb_e"] == _bv(0))
    slot_cache_empty = z3.And(s["c_h0"] == _bv(0), s["c_d0"] == _bv(0), s["c_h1"] == _bv(0), s["c_d1"] == _bv(0))

    # Non-negativity & ordering bounds
    bounds = z3.And(
        *[v >= _bv(0) for v in s.values()],
        s["pc"] <= _bv(_PC_OFF),
        s["durable"] <= s["floor"],
        s["floor"] <= s["epoch"],
        s["slot"] <= _bv(2),
        s["d_sa_s"] <= _bv(2),
        s["d_sb_s"] <= _bv(2),
        s["c_sa_s"] <= _bv(2),
        s["c_sb_s"] <= _bv(2),
        s["d_sa_e"] <= s["epoch"],
        s["d_sb_e"] <= s["epoch"],
        s["c_sa_e"] <= s["epoch"],
        s["c_sb_e"] <= s["epoch"],
        s["d_h0"] <= s["epoch"],
        s["d_d0"] <= s["epoch"],
        s["d_h1"] <= s["epoch"],
        s["d_d1"] <= s["epoch"],
        s["c_h0"] <= s["epoch"],
        s["c_d0"] <= s["epoch"],
        s["c_h1"] <= s["epoch"],
        s["c_d1"] <= s["epoch"],
    )

    # Current disk superblock is always consistent with its slot on disk & >= floor, durable
    cur_disk_ok = z3.And(
        z3.Implies(cur_e > _bv(0), slot_valid_on_disk(cur_e, cur_s)),
        cur_e >= s["floor"],
        z3.Implies(s["durable"] > _bv(0), z3.And(cur_e >= s["durable"], cur_s <= _bv(1))),
    )

    # Idle or Off: cache is completely empty
    inv_idle_off = z3.Implies(
        z3.Or(s["pc"] == _bv(_PC_IDLE), s["pc"] == _bv(_PC_OFF)),
        all_cache_empty,
    )

    # Clear sets slot = 2 and durable = 0 simultaneously
    inv_clear_slot = z3.Implies(
        z3.And(s["pc"] >= _bv(_PC_DATA), s["pc"] <= _bv(_PC_QUIESCE), s["slot"] == _bv(2)),
        s["durable"] == _bv(0),
    )

    # Active pre-super phases (data, header, barrier, super): superblock cache is empty,
    # current disk superblock < epoch, and inactive slot does not alias cur_s!
    in_pre_super = z3.Or(
        s["pc"] == _bv(_PC_DATA),
        s["pc"] == _bv(_PC_HEADER),
        s["pc"] == _bv(_PC_BARRIER),
        s["pc"] == _bv(_PC_SUPER),
    )
    inv_pre_super = z3.Implies(
        in_pre_super,
        z3.And(
            super_cache_empty,
            cur_e < s["epoch"],
            z3.Implies(
                z3.And(cur_e > _bv(0), cur_s <= _bv(1)),
                z3.And(
                    s["slot"] != cur_s,
                    z3.Implies(cur_s == _bv(0), z3.And(s["c_h0"] == _bv(0), s["c_d0"] == _bv(0))),
                    z3.Implies(cur_s == _bv(1), z3.And(s["c_h1"] == _bv(0), s["c_d1"] == _bv(0))),
                ),
            ),
        ),
    )

    # Data/Header have slot in {0, 1}; Header has data written; Barrier has data+header written
    inv_data_header_barrier = z3.And(
        z3.Implies(z3.Or(s["pc"] == _bv(_PC_DATA), s["pc"] == _bv(_PC_HEADER)), s["slot"] <= _bv(1)),
        z3.Implies(
            s["pc"] == _bv(_PC_HEADER),
            z3.And(
                z3.Implies(s["slot"] == _bv(0), f_d0 == s["epoch"]),
                z3.Implies(s["slot"] == _bv(1), f_d1 == s["epoch"]),
            ),
        ),
        z3.Implies(
            s["pc"] == _bv(_PC_BARRIER),
            slot_valid_in_seen(s["epoch"], s["slot"]),
        ),
    )

    # At pc == super: FlushSlot has already drained cache and persisted inactive slot!
    inv_super = z3.Implies(
        s["pc"] == _bv(_PC_SUPER),
        z3.And(
            all_cache_empty,
            slot_valid_on_disk(s["epoch"], s["slot"]),
        ),
    )

    # At pc == quiesce: slots are flushed, inactive slot is on disk, and either the alternate copy
    # is cached (leaving the previous copy untouched on disk!) OR already evicted to disk.
    old_sa_ok = z3.And(
        s["c_sa_e"] == _bv(0),
        s["d_sa_e"] >= s["floor"],
        s["d_sa_e"] < s["epoch"],
        z3.Implies(s["d_sa_e"] > _bv(0), slot_valid_on_disk(s["d_sa_e"], s["d_sa_s"])),
        z3.Implies(s["durable"] > _bv(0), z3.And(s["d_sa_e"] >= s["durable"], s["d_sa_s"] <= _bv(1))),
        z3.Or(
            z3.And(s["c_sb_e"] == s["epoch"], s["c_sb_s"] == s["slot"]),
            z3.And(s["c_sb_e"] == _bv(0), s["d_sb_e"] == s["epoch"], s["d_sb_s"] == s["slot"]),
        ),
    )
    old_sb_ok = z3.And(
        s["c_sb_e"] == _bv(0),
        s["d_sb_e"] >= s["floor"],
        s["d_sb_e"] < s["epoch"],
        z3.Implies(s["d_sb_e"] > _bv(0), slot_valid_on_disk(s["d_sb_e"], s["d_sb_s"])),
        z3.Implies(s["durable"] > _bv(0), z3.And(s["d_sb_e"] >= s["durable"], s["d_sb_s"] <= _bv(1))),
        z3.Or(
            z3.And(s["c_sa_e"] == s["epoch"], s["c_sa_s"] == s["slot"]),
            z3.And(s["c_sa_e"] == _bv(0), s["d_sa_e"] == s["epoch"], s["d_sa_s"] == s["slot"]),
        ),
    )
    inv_quiesce = z3.Implies(
        s["pc"] == _bv(_PC_QUIESCE),
        z3.And(
            slot_cache_empty,
            slot_valid_on_disk(s["epoch"], s["slot"]),
            z3.Or(old_sa_ok, old_sb_ok),
        ),
    )

    return z3.And(
        bounds,
        cur_disk_ok,
        inv_idle_off,
        inv_clear_slot,
        inv_pre_super,
        inv_data_header_barrier,
        inv_super,
        inv_quiesce,
    )


def _prove_unbounded_induction_z3() -> tuple[bool, list[dict[str, Any]]]:
    """Prove Init => Inv, Inv /\\ Step => Inv', and Inv => Safety over unbounded epochs in Z3 5.5.0."""
    s = _make_state_vars("s")
    sp = _make_state_vars("sp")
    inv_s = _inductive_invariant(s)
    inv_sp = _inductive_invariant(sp)

    # 1. Base case: Init => Inv
    sol_init = z3.Solver()
    sol_init.set("timeout", 2000)
    sol_init.add(_init_pred(s), z3.Not(inv_s))
    base_ok = sol_init.check() == z3.unsat

    # 2. Safety: Inv => CheckpointSurvives /\ NeverOlder /\ NeverMixed
    sol_safe = z3.Solver()
    sol_safe.set("timeout", 2000)
    sol_safe.add(inv_s, z3.Not(_safety_pred(s)))
    safe_ok = sol_safe.check() == z3.unsat

    # 3. Inductive step: for every transition t, Inv(s) /\ t(s, sp) => Inv(sp)
    step_ok = True
    failed_steps: list[str] = []
    for tname, trel in _step_relations(s, sp, barrier=True, two_copies=True, clear_commits=True, header_before_super=True):
        sol_step = z3.Solver()
        sol_step.set("timeout", 2000)
        sol_step.add(inv_s, trel, z3.Not(inv_sp))
        if sol_step.check() != z3.unsat:
            step_ok = False
            failed_steps.append(tname)

    all_ok = base_ok and safe_ok and step_ok
    claims_out = [
        claim("z3_superblock_inductive_base", PROVEN if base_ok else REFUTED),
        claim(
            "z3_superblock_inductive_step",
            PROVEN if step_ok else REFUTED,
            "" if step_ok else f"failed transitions: {', '.join(failed_steps)}",
        ),
        claim("z3_flush_barrier_checkpoint_survives", PROVEN if safe_ok else REFUTED),
        claim("z3_superblock_generation_monotonic", PROVEN if all_ok else REFUTED),
    ]
    return all_ok, claims_out


def _extract_bmc_counterexample_z3(
    *,
    barrier: bool,
    two_copies: bool,
    clear_commits: bool,
    header_before_super: bool,
    max_depth: int = 16,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Run incremental Z3 BMC on a sabotaged ``SuperblockRecovery`` config to extract a shortest violating trace."""
    solver = z3.Solver()
    solver.set("timeout", 5000)
    states: list[dict[str, Any]] = [_make_state_vars("t0")]
    action_sel: list[Any] = []
    step_names_list: list[str] = []
    solver.add(_init_pred(states[0]))

    for depth in range(1, max_depth + 1):
        states.append(_make_state_vars(f"t{depth}"))
        act_var = z3.Int(f"act_{depth - 1}")
        action_sel.append(act_var)
        rels = _step_relations(
            states[depth - 1],
            states[depth],
            barrier=barrier,
            two_copies=two_copies,
            clear_commits=clear_commits,
            header_before_super=header_before_super,
        )
        if depth == 1:
            step_names_list = [name for name, _ in rels]
        solver.add(act_var >= 0, act_var < len(rels))
        solver.add(z3.Or(*[z3.And(act_var == idx, rel) for idx, (_, rel) in enumerate(rels)]))

        if depth < 2:
            continue

        solver.push()
        solver.add(z3.Not(_safety_pred(states[depth])))
        if solver.check() == z3.sat:
            model = solver.model()
            solver.pop()

            def _val(expr: Any, _m: Any = model) -> int:
                return int(_m.eval(expr, model_completion=True).as_long())

            def _state_dict(st: Mapping[str, Any], act_name: str | None, step_idx: int) -> dict[str, Any]:
                pc_int = _val(st["pc"])
                dirty = [
                    k for k in ("c_sa_e", "c_sb_e", "c_h0", "c_d0", "c_h1", "c_d1") if _val(st[k]) != 0
                ]
                out: dict[str, Any] = {
                    "at_epoch": step_idx,
                    "pc": _PC_NAMES.get(pc_int, str(pc_int)),
                    "epoch": _val(st["epoch"]),
                    "slot": _val(st["slot"]),
                    "durable": _val(st["durable"]),
                    "floor": _val(st["floor"]),
                    "load": _val(_load_expr(st)),
                    "disk_superA": {"epoch": _val(st["d_sa_e"]), "slot": _val(st["d_sa_s"])},
                    "disk_superB": {"epoch": _val(st["d_sb_e"]), "slot": _val(st["d_sb_s"])},
                    "barrier_active": barrier,
                    "cache_dirty": dirty,
                    "tid": 2,
                }
                if act_name is not None:
                    if act_name.startswith("Evict_"):
                        out["evicted_sector"] = act_name.removeprefix("Evict_")
                        out["partial_bytes"] = 512
                    elif act_name == "PowerCut":
                        out["fault_kind"] = "power_cut_drop_unflushed"
                        out["tear_sector"] = None
                return out

            raw_steps: list[tuple[str | None, dict[str, Any]]] = [
                (None, _state_dict(states[0], None, 0))
            ]
            for t in range(depth):
                act_idx = int(model.eval(action_sel[t], model_completion=True).as_long())
                act_name = step_names_list[act_idx]
                raw_steps.append((act_name, _state_dict(states[t + 1], act_name, t + 1)))

            final_ld = _val(_load_expr(states[depth]))
            final_dur = _val(states[depth]["durable"])
            prop_name = "CheckpointSurvives" if final_ld < final_dur else "NeverOlder"
            ce = trace(
                "SuperblockRecovery",
                prop_name,
                "invariant",
                raw_steps,
                source="z3-5.5.0-bmc",
                minimal=True,
            )
            witness = counterexample_to_witness_v1(ce)
            return ce, witness
        solver.pop()

    raise LogosError("SOLVER_ERROR", f"Z3 BMC did not find refutation within depth {max_depth}")


# =============================================================================
# 4. Lean 4.36.0+ Pure Functional Model (Zero sorry, Standard Axioms Only)
# =============================================================================

SUPERBLOCK_RECOVERY_LEAN_MODULE = "SuperblockRecoveryModel"

SUPERBLOCK_RECOVERY_LEAN_SOURCE = """-- Auto-generated by Logos ADR-0022 (LAPLACE-301/315): Pure Functional Model of
-- Laplace kernel/snapshot_store.c + include/ab_superblock.h SuperblockRecovery.
-- Verified under standard Lean 4 axioms strictly subset of {propext, Classical.choice, Quot.sound}.

namespace SuperblockRecoveryModel

structure Sector where
  epoch : Nat
  slot : Nat
  deriving DecidableEq, Repr

structure Disk where
  superA : Sector
  superB : Sector
  header0 : Nat
  data0 : Nat
  header1 : Nat
  data1 : Nat
  deriving DecidableEq, Repr

def currentSuper (d : Disk) : Sector :=
  if d.superA.epoch > d.superB.epoch then d.superA else d.superB

def slotMatches (d : Disk) (s ep : Nat) : Bool :=
  if s == 0 then d.header0 == ep && d.data0 == ep
  else if s == 1 then d.header1 == ep && d.data1 == ep
  else false

def loadEpoch (d : Disk) : Nat :=
  let sb := currentSuper d
  if sb.epoch > 0 && sb.slot ≤ 1 && slotMatches d sb.slot sb.epoch then sb.epoch else 0

def abSeqNext (seq : Nat) : Nat :=
  seq + 1

def inactiveSlot (activeSlot : Nat) : Nat :=
  1 - activeSlot

def flushInactiveSlot (d : Disk) (targetSlot newEpoch : Nat) : Disk :=
  if targetSlot == 0 then
    { d with header0 := newEpoch, data0 := newEpoch }
  else
    { d with header1 := newEpoch, data1 := newEpoch }

def writeAlternateSuper (d : Disk) (newEpoch targetSlot : Nat) : Disk :=
  if d.superA.epoch > d.superB.epoch then
    { d with superB := { epoch := newEpoch, slot := targetSlot } }
  else
    { d with superA := { epoch := newEpoch, slot := targetSlot } }

def tearAlternateSuper (d : Disk) : Disk :=
  if d.superA.epoch > d.superB.epoch then
    { d with superB := { epoch := 0, slot := 0 } }
  else
    { d with superA := { epoch := 0, slot := 0 } }

theorem ab_seq_strictly_monotonic (seq : Nat) : seq < abSeqNext seq := by
  unfold abSeqNext
  omega

theorem inactive_slot_disjoint (s : Nat) (hs : s ≤ 1) :
    inactiveSlot s ≠ s ∧ inactiveSlot s ≤ 1 := by
  unfold inactiveSlot
  omega

theorem flush_barrier_commit_recovers_new_epoch
    (d : Disk) (newEpoch targetSlot : Nat)
    (hslot : targetSlot ≤ 1)
    (hgtA : newEpoch > d.superA.epoch)
    (hgtB : newEpoch > d.superB.epoch) :
    loadEpoch (writeAlternateSuper (flushInactiveSlot d targetSlot newEpoch) newEpoch targetSlot) = newEpoch := by
  unfold loadEpoch writeAlternateSuper flushInactiveSlot currentSuper slotMatches
  by_cases h0 : targetSlot = 0
  · subst h0
    by_cases hcmp : d.superA.epoch > d.superB.epoch
    · simp only [beq_self_eq_true, ↓reduceIte, hcmp]
      have hnot : ¬ (d.superA.epoch > newEpoch) := by omega
      have hpos : 0 < newEpoch := by omega
      simp [hnot, hpos]
    · simp only [beq_self_eq_true, ↓reduceIte, hcmp]
      have hpos : 0 < newEpoch := by omega
      simp [hgtB, hpos]
  · have h1 : targetSlot = 1 := by omega
    subst h1
    by_cases hcmp : d.superA.epoch > d.superB.epoch
    · simp only [beq_iff_eq, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, hcmp]
      have hnot : ¬ (d.superA.epoch > newEpoch) := by omega
      have hpos : 0 < newEpoch := by omega
      simp [hnot, hpos]
    · simp only [beq_iff_eq, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, hcmp]
      have hpos : 0 < newEpoch := by omega
      simp [hgtB, hpos]

theorem power_cut_before_superblock_preserves_durable
    (d : Disk) (newEpoch : Nat)
    (hvalid : (currentSuper d).slot ≤ 1) :
    loadEpoch (flushInactiveSlot d (inactiveSlot (currentSuper d).slot) newEpoch) = loadEpoch d := by
  unfold loadEpoch flushInactiveSlot inactiveSlot currentSuper slotMatches at *
  by_cases hcmp : d.superA.epoch > d.superB.epoch
  · simp only [hcmp, ↓reduceIte] at hvalid ⊢
    by_cases hs : d.superA.slot = 0
    · simp [hcmp, hs]
    · have hs1 : d.superA.slot = 1 := by omega
      simp [hcmp, hs1]
  · simp only [hcmp, ↓reduceIte] at hvalid ⊢
    by_cases hs : d.superB.slot = 0
    · simp [hcmp, hs]
    · have hs1 : d.superB.slot = 1 := by omega
      simp [hcmp, hs1]

theorem torn_superblock_falls_back_to_durable
    (d : Disk) (hpos : (currentSuper d).epoch > 0) :
    loadEpoch (tearAlternateSuper d) = loadEpoch d := by
  unfold loadEpoch tearAlternateSuper currentSuper at *
  by_cases hcmp : d.superA.epoch > d.superB.epoch
  · simp only [hcmp, ↓reduceIte] at hpos ⊢
    simp [hpos, slotMatches]
  · simp only [hcmp, ↓reduceIte] at hpos ⊢
    have hnot : ¬ (0 > d.superB.epoch) := by omega
    simp [hnot, slotMatches]

end SuperblockRecoveryModel
"""


# =============================================================================
# 5. Folded Glossa logos.model-v1 Specification & Conformance Harness
# =============================================================================


def build_superblock_glossa_model(*, barrier_enabled: bool = True) -> dict[str, Any]:
    """Build a bounded ``logos.model-v1`` for Folded Glossa lowering & exhaustive BFS conformance."""
    flush_effect: dict[str, Any] = (
        {"pc": "super", "slot_dirty": False, "slot_flushed": True}
        if barrier_enabled
        else {"pc": "super"}
    )
    return {
        "contract": "logos.model-v1",
        "name": "SuperblockRecoveryGlossa" if barrier_enabled else "SuperblockRecoveryGlossaNoBarrier",
        "variables": {
            "pc": {"type": "enum", "values": ["idle", "data", "header", "barrier", "super", "quiesce", "off"]},
            "epoch": {"type": "int", "min": 0, "max": 2},
            "durable": {"type": "int", "min": 0, "max": 2},
            "active_slot": {"type": "int", "min": 0, "max": 1},
            "slot_dirty": {"type": "bool"},
            "slot_flushed": {"type": "bool"},
            "super_pending": {"type": "bool"},
            "super_on_disk": {"type": "bool"},
            "load_ok": {"type": "bool"},
        },
        "init": {
            "op": "and",
            "args": [
                {"op": "==", "args": [{"var": "pc"}, "idle"]},
                {"op": "==", "args": [{"var": "epoch"}, 0]},
                {"op": "==", "args": [{"var": "durable"}, 0]},
                {"op": "==", "args": [{"var": "active_slot"}, 0]},
                {"op": "not", "args": [{"var": "slot_dirty"}]},
                {"op": "not", "args": [{"var": "slot_flushed"}]},
                {"op": "not", "args": [{"var": "super_pending"}]},
                {"op": "not", "args": [{"var": "super_on_disk"}]},
                {"var": "load_ok"},
            ],
        },
        "actions": [
            {
                "name": "begin",
                "guard": {
                    "op": "and",
                    "args": [
                        {"op": "==", "args": [{"var": "pc"}, "idle"]},
                        {"op": "<", "args": [{"var": "epoch"}, 2]},
                    ],
                },
                "effect": {
                    "pc": "data",
                    "epoch": {"op": "+", "args": [{"var": "epoch"}, 1]},
                    "slot_dirty": False,
                    "slot_flushed": False,
                    "super_pending": False,
                    "super_on_disk": False,
                },
            },
            {
                "name": "write_data",
                "guard": {"op": "==", "args": [{"var": "pc"}, "data"]},
                "effect": {"pc": "header", "slot_dirty": True},
            },
            {
                "name": "write_header",
                "guard": {"op": "==", "args": [{"var": "pc"}, "header"]},
                "effect": {"pc": "barrier", "slot_dirty": True},
            },
            {
                "name": "flush_slot",
                "guard": {"op": "==", "args": [{"var": "pc"}, "barrier"]},
                "effect": flush_effect,
            },
            {
                "name": "write_super",
                "guard": {"op": "==", "args": [{"var": "pc"}, "super"]},
                "effect": {"pc": "quiesce", "super_pending": True},
            },
            {
                "name": "evict_super",
                "guard": {
                    "op": "and",
                    "args": [
                        {"op": "==", "args": [{"var": "pc"}, "quiesce"]},
                        {"var": "super_pending"},
                    ],
                },
                "effect": {"super_pending": False, "super_on_disk": True},
            },
            {
                "name": "quiesce",
                "guard": {"op": "==", "args": [{"var": "pc"}, "quiesce"]},
                "effect": {
                    "pc": "idle",
                    "durable": {"var": "epoch"},
                    "active_slot": {"op": "-", "args": [1, {"var": "active_slot"}]},
                    "slot_dirty": False,
                    "slot_flushed": False,
                    "super_pending": False,
                    "super_on_disk": False,
                },
            },
            {
                "name": "power_cut",
                "guard": {"op": "!=", "args": [{"var": "pc"}, "off"]},
                "effect": {
                    "pc": "off",
                    "slot_dirty": False,
                    "super_pending": False,
                    "load_ok": {
                        "op": "or",
                        "args": [
                            {"op": "not", "args": [{"var": "super_on_disk"}]},
                            {"var": "slot_flushed"},
                            {"op": "==", "args": [{"var": "durable"}, 0]},
                        ],
                    },
                },
            },
            {
                "name": "reboot",
                "guard": {
                    "op": "and",
                    "args": [
                        {"op": "==", "args": [{"var": "pc"}, "off"]},
                        {"var": "load_ok"},
                    ],
                },
                "effect": {
                    "pc": "idle",
                    "durable": {"op": "ite", "args": [{"var": "super_on_disk"}, {"var": "epoch"}, {"var": "durable"}]},
                    "active_slot": {
                        "op": "ite",
                        "args": [
                            {"var": "super_on_disk"},
                            {"op": "-", "args": [1, {"var": "active_slot"}]},
                            {"var": "active_slot"},
                        ],
                    },
                    "slot_flushed": False,
                    "super_on_disk": False,
                },
            },
        ],
        "properties": [
            {
                "name": "checkpoint_survives",
                "kind": "invariant",
                "expr": {
                    "op": "=>",
                    "args": [
                        {"op": "==", "args": [{"var": "pc"}, "off"]},
                        {"var": "load_ok"},
                    ],
                },
            },
            {
                "name": "durable_le_epoch",
                "kind": "invariant",
                "expr": {"op": "<=", "args": [{"var": "durable"}, {"var": "epoch"}]},
            },
            {
                "name": "flush_before_super_on_disk",
                "kind": "invariant",
                "expr": {
                    "op": "=>",
                    "args": [{"var": "super_on_disk"}, {"var": "slot_flushed"}],
                },
            },
        ],
    }


def run_superblock_glossa_conformance(*, barrier_enabled: bool = True) -> dict[str, Any]:
    """Lower ``SuperblockRecovery`` to Rust and C via Folded Glossa and verify exhaustive BFS conformance."""
    model = build_superblock_glossa_model(barrier_enabled=barrier_enabled)
    if not barrier_enabled:
        bfs = run_exhaustive_bfs_conformance(model)
        return {
            "passed": False,
            "pre_emit_gate_rejected": True,
            "conformance": bfs,
            "rust_code_sha256": None,
            "c_code_sha256": None,
        }

    rust_rcpt = emit_model(model, target="rust", require_proof=True)
    c_rcpt = emit_model(model, target="c", require_proof=True)
    rust_emitted = rust_rcpt["result"]["emitted"]
    c_emitted = c_rcpt["result"]["emitted"]
    conformance = rust_rcpt["result"]["conformance"]
    return {
        "passed": bool(conformance["passed"]),
        "pre_emit_gate_rejected": False,
        "conformance": conformance,
        "rust_code": rust_emitted["rust_code"],
        "rust_code_sha256": rust_emitted["code_sha256"],
        "c_code": c_emitted["c_code"],
        "c_code_sha256": c_emitted["code_sha256"],
        "rust_receipt_id": rust_rcpt["receipt_id"],
        "c_receipt_id": c_rcpt["receipt_id"],
    }


# =============================================================================
# 6. Top-Level Entry Point: verify_snapshot_store (logos.receipt-v1)
# =============================================================================


def _load_sources(
    *,
    snapshot_store_c: str | None,
    snapshot_store_path: str | Path | None,
    ab_superblock_h: str | None,
    ab_superblock_path: str | Path | None,
) -> tuple[str, str | None, dict[str, str]]:
    files: dict[str, str] = {}
    if snapshot_store_c is None:
        if snapshot_store_path is None:
            raise LogosError("INVALID_DOCUMENT", "provide either snapshot_store_c or snapshot_store_path")
        p = Path(snapshot_store_path)
        if not p.is_file():
            raise LogosError("INVALID_DOCUMENT", f"snapshot_store_path does not exist: {p}")
        snapshot_store_c = p.read_text(encoding="utf-8")
        files["kernel/snapshot_store.c"] = digest(snapshot_store_c.encode("utf-8"))
        if ab_superblock_h is None and ab_superblock_path is None:
            sibling = p.parents[1] / "include" / "ab_superblock.h"
            if sibling.is_file():
                ab_superblock_path = sibling
    else:
        files["kernel/snapshot_store.c"] = digest(snapshot_store_c.encode("utf-8"))

    if ab_superblock_h is None and ab_superblock_path is not None:
        ab_p = Path(ab_superblock_path)
        if not ab_p.is_file():
            raise LogosError("INVALID_DOCUMENT", f"ab_superblock_path does not exist: {ab_p}")
        ab_superblock_h = ab_p.read_text(encoding="utf-8")
    if ab_superblock_h is not None:
        files["include/ab_superblock.h"] = digest(ab_superblock_h.encode("utf-8"))

    return snapshot_store_c, ab_superblock_h, files


def verify_snapshot_store(
    *,
    snapshot_store_c: str | None = None,
    snapshot_store_path: str | Path | None = None,
    ab_superblock_h: str | None = None,
    ab_superblock_path: str | Path | None = None,
    barrier_enabled: bool | None = None,
    two_copies: bool | None = None,
    clear_commits: bool | None = None,
    run_lean: bool = True,
    run_glossa: bool = True,
    run_cbmc: bool = True,
    name: str = "SuperblockRecovery",
    limits: Limits = Limits(LONG),  # noqa: B008
) -> dict[str, Any]:
    """Self-verify Laplace ``kernel/snapshot_store.c`` with CBMC + Z3 5.5.0 + Lean 4 + Folded Glossa."""
    c_src, ab_src, files = _load_sources(
        snapshot_store_c=snapshot_store_c,
        snapshot_store_path=snapshot_store_path,
        ab_superblock_h=ab_superblock_h,
        ab_superblock_path=ab_superblock_path,
    )
    input_dig = digest(
        {
            "files": files,
            "barrier_enabled": barrier_enabled,
            "two_copies": two_copies,
            "clear_commits": clear_commits,
            "run_lean": run_lean,
            "run_glossa": run_glossa,
        }
    )
    digs = compute_solver_digests(("z3", "lean", "lean4export"))

    def _run() -> Outcome:
        inspection = inspect_snapshot_store_c(
            c_src,
            ab_src,
            barrier_enabled=barrier_enabled,
            two_copies=two_copies,
            clear_commits=clear_commits,
        )
        harness_desc = generate_cbmc_harness(inspection)
        cbmc_info = _execute_cbmc_if_installed(harness_desc, limits) if run_cbmc else {
            **harness_desc,
            "cbmc_available": bool(shutil.which("cbmc")),
            "cbmc_executed": False,
            "cbmc_passed": None,
        }
        bv_ok, bv_claims = _prove_bv_ub_safety_z3()

        # Sabotaged or non-compliant C implementation -> REFUTED + logos.witness-v1 (state_trace)
        if not inspection["all_invariants_enabled"] or not bv_ok:
            ce, witness = _extract_bmc_counterexample_z3(
                barrier=bool(inspection["flush_barrier_before_superblock"]),
                two_copies=bool(inspection["two_copies"]),
                clear_commits=bool(inspection["clear_commits"]),
                header_before_super=bool(inspection["header_before_superblock"]),
            )
            glossa_info = (
                run_superblock_glossa_conformance(barrier_enabled=False) if run_glossa else None
            )
            refuted_claims = [
                *bv_claims,
                claim(
                    "flush_before_superblock_commit",
                    REFUTED,
                    f"violations={', '.join(inspection['violations']) or 'bv_ub_failure'}",
                ),
            ]
            return Outcome(
                REFUTED,
                bounds={"bmc_steps": len(ce["steps"]) - 1, "cbmc_executed": bool(cbmc_info["cbmc_executed"])},
                claims=refuted_claims,
                counterexample=ce,
                witness=witness,
                statistics={
                    "bv_checks_passed": sum(1 for c in bv_claims if c["status"] == PROVEN),
                    "counterexample_steps": len(ce["steps"]) - 1,
                    "violations": len(inspection["violations"]),
                },
                result={
                    "inspection": inspection,
                    "cbmc": cbmc_info,
                    "glossa": glossa_info,
                    "witness": witness,
                },
                solver_digests=digs,
                input_sha256=input_dig,
                bindings_sha256=bindings_sha256(),
            )

        # Valid C implementation -> Unbounded Z3 induction + Lean 4 standard-axiom check + Glossa BFS
        ind_ok, ind_claims = _prove_unbounded_induction_z3()
        all_claims: list[dict[str, Any]] = [*bv_claims, *ind_claims]

        lean_rcpt: dict[str, Any] | None = None
        lean_axioms: list[str] = []
        lean_ok = True
        if run_lean:
            lean_rcpt = check_lean_proof(
                SUPERBLOCK_RECOVERY_LEAN_MODULE,
                {SUPERBLOCK_RECOVERY_LEAN_MODULE: SUPERBLOCK_RECOVERY_LEAN_SOURCE},
                limits=limits,
            )
            lean_axioms = list(lean_rcpt.get("lean_axioms_used") or [])
            lean_ok = lean_rcpt["status"] in (PROVEN, BOUNDED) and set(lean_axioms) <= STANDARD_LEAN_AXIOMS
            all_claims.append(
                claim(
                    "lean4_standard_axioms_verified",
                    PROVEN if lean_rcpt["status"] == PROVEN and set(lean_axioms) <= STANDARD_LEAN_AXIOMS else lean_rcpt["status"],
                )
            )

        glossa_info = run_superblock_glossa_conformance(barrier_enabled=True) if run_glossa else None
        glossa_ok = True if glossa_info is None else bool(glossa_info["passed"])
        if glossa_info is not None:
            all_claims.append(
                claim(
                    "glossa_rust_c_bfs_conformance",
                    PROVEN if glossa_ok else REFUTED,
                )
            )

        cbmc_ok = cbmc_info["cbmc_passed"] is not False
        if not (ind_ok and lean_ok and glossa_ok and cbmc_ok):
            raise LogosError(
                "SOLVER_ERROR",
                f"verification sub-gate failed (z3_ind={ind_ok}, lean={lean_ok}, glossa={glossa_ok}, cbmc={cbmc_ok})",
            )

        return Outcome(
            PROVEN,
            bounds=None,
            claims=all_claims,
            statistics={
                "bv_checks_passed": len(bv_claims),
                "z3_induction_claims": len(ind_claims),
                "lean_theorems": len((lean_rcpt or {}).get("claims", [])),
                "glossa_states_explored": int(((glossa_info or {}).get("conformance") or {}).get("states_explored", 0)),
                "glossa_transitions_checked": int(
                    ((glossa_info or {}).get("conformance") or {}).get("transitions_checked", 0)
                ),
            },
            result={
                "inspection": inspection,
                "cbmc": cbmc_info,
                "z3_proof": {"unbounded_induction": True, "bv_ub_free": True},
                "lean_proof": (
                    {
                        "module": SUPERBLOCK_RECOVERY_LEAN_MODULE,
                        "status": lean_rcpt["status"],
                        "receipt_id": lean_rcpt["receipt_id"],
                        "allowed_axioms": sorted(STANDARD_LEAN_AXIOMS),
                        "axioms_used": lean_axioms,
                        "theorems": [c["name"] for c in lean_rcpt["claims"]],
                        "source_sha256": digest(SUPERBLOCK_RECOVERY_LEAN_SOURCE.encode("utf-8")),
                    }
                    if lean_rcpt is not None
                    else None
                ),
                "glossa": glossa_info,
            },
            solver_digests=digs,
            input_sha256=input_dig,
            lean_axioms_used=lean_axioms,
            bindings_sha256=bindings_sha256(),
        )

    return issue(
        Subject(name, "model", {"input_sha256": input_dig, "target": "kernel/snapshot_store.c"}, files),
        Backend("logos-laplace-snapshot-verifier", __version__, digs["z3"], effective_sandbox_mode()),
        _run,
    )
