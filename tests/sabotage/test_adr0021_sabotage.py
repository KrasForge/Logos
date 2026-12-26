"""ADR-0021 Mandatory Sabotage Gates (SAB-LOGOS-01..05) & Five-Plane Kernel Verification Suite.

Covers LOGOS-220..239:
- SAB-LOGOS-01: Vacuous TLA+ & vacuous SVA rejection -> VACUOUS_SPEC_ERROR (exit 3)
- SAB-LOGOS-02: Custom Lean axiom, hidden sorry, & native_decide -> UNSOUND_AXIOM_ERROR (exit 3)
- SAB-LOGOS-03: ADR-0020 plugin #061 pg bypass, WASM WASI import, plugin #201 -> <150ms MODULO-ARCH-001..004
- SAB-LOGOS-04: Concurrent Heavy SymbiYosys + Apalache serialize via heavy_solver.flock while Fast check-arch <200ms
- SAB-LOGOS-05: 65h hard commitments in 40h /plan-cycle -> Clingo UNSAT with exact conflicting IDs in logos.witness-v1
- Four canonical wire schemas, Planes 1-5, HiGHS LP/MILP/QP, ADR-008 normative Z3, SystemRDL, Charon+Aeneas pilot.
"""

from __future__ import annotations

import json
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import pytest
from conftest import ROOT, fixture

from logos import cli, contracts, kernel, lower
from logos.contracts import ARCH_VERDICT, ENVELOPE, RECEIPT, WITNESS, LogosError, canonical, validate
from logos.kernel.aeneas_pilot import run_aeneas_pilot
from logos.kernel.datalog_aot import check_arch, run_bitemporal_kg_rules
from logos.kernel.gates import (
    STANDARD_LEAN_AXIOMS,
    check_lean_proof,
    check_non_vacuity,
    check_normative_compliance,
    counterexample_to_witness_v1,
    run_hw_formal_and_lec,
)
from logos.kernel.lanes import (
    FAST_LANE_MEMORY_MIB,
    FAST_LANE_TIMEOUT_MS,
    HEAVY_COMPACT_MEMORY_MIB,
    HEAVY_WORKSTATION_MEMORY_MIB,
    OIKOS_SLICE_NAME,
    SPILL_THRESHOLD_BYTES,
    Lane,
    LaneConfig,
    SpillArtifactWriter,
    TwoLaneScheduler,
    classify_lane,
)
from logos.kernel.optimize import (
    cgroup_cpu_quota,
    plan_cycle_with_witness,
    rank_inbox_blockers,
    solve_budgeted_monitor_placement_milp,
    solve_linear_milp_qp,
)
from logos.kernel.sandbox import (
    PINNED_SOLVER_MANIFEST,
    build_bwrap_argv,
    compute_solver_digests,
)
from logos.lower.glossa import emit_model
from logos.lower.rdl import emit_rdl
from logos.mcp.tracing import InMemorySpanExporter, Tracer
from logos.receipt import EXIT, OPTIMAL_SAT, PROVEN, REFUTED, UNSAT, UNSOUND_AXIOM_ERROR, VACUOUS_SPEC_ERROR
from logos.runners import tla

# =============================================================================
# SAB-LOGOS-01: Universal TLA+ & SVA Non-Vacuity Gate (exit 3)
# =============================================================================


def test_sab_logos_01_vacuous_tla_and_sva_fail_closed():
    """SAB-LOGOS-01: Vacuous TLA+ and vacuous SVA both fail closed with VACUOUS_SPEC_ERROR (exit 3)."""
    vacuous_tla = """
---- MODULE VacuousInit ----
EXTENDS Integers
VARIABLE x
Init == x = 0 /\\ x = 1
Next == x' = x + 1
Inv == x >= 0
====
"""
    tla_rcpt = check_non_vacuity(vacuous_tla, kind="tla", name="vacuous_tla_init", run_tlc=False)
    validate(tla_rcpt, RECEIPT)
    assert tla_rcpt["status"] == VACUOUS_SPEC_ERROR
    assert tla_rcpt["error"]["code"] == VACUOUS_SPEC_ERROR
    assert EXIT[tla_rcpt["status"]] == 3

    vacuous_next_tla = """
---- MODULE VacuousNext ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == FALSE
Inv == x = 0
====
"""
    next_rcpt = check_non_vacuity(vacuous_next_tla, kind="tla", name="vacuous_tla_next", run_tlc=False)
    assert next_rcpt["status"] == VACUOUS_SPEC_ERROR
    assert EXIT[next_rcpt["status"]] == 3

    # Vacuous SVA: reset tied permanently active (SAB-HW-01)
    vacuous_sva = """
module bus_arbiter (input logic clk, input logic req, output logic gnt);
  logic rst;
  assign rst = 1'b1;
  assert property (@(posedge clk) disable iff (rst) req |-> ##1 gnt);
  cover property (@(posedge clk) disable iff (rst) req && gnt);
endmodule
"""
    sva_rcpt = check_non_vacuity(vacuous_sva, kind="sva", name="vacuous_sva_reset")
    validate(sva_rcpt, RECEIPT)
    assert sva_rcpt["status"] == VACUOUS_SPEC_ERROR
    assert sva_rcpt["error"]["code"] == VACUOUS_SPEC_ERROR
    assert EXIT[sva_rcpt["status"]] == 3

    # Vacuous SVA: dead antecedent (1'b0 |-> ...)
    dead_ant_sva = """
module dead_ant (input logic clk, input logic a, input logic b);
  assert property (@(posedge clk) 1'b0 |-> b);
  cover property (@(posedge clk) a);
endmodule
"""
    dead_rcpt = check_non_vacuity(dead_ant_sva, kind="sva", name="vacuous_sva_dead_ant")
    assert dead_rcpt["status"] == VACUOUS_SPEC_ERROR
    assert EXIT[dead_rcpt["status"]] == 3

    # Also verify run_hw_formal_and_lec refuses vacuous SVA automatically
    hw_vac = run_hw_formal_and_lec({"design_id": "sab_hw_01", "mode": "prove", "sva_source": vacuous_sva})
    assert hw_vac["status"] == VACUOUS_SPEC_ERROR
    assert hw_vac["cover_obligations_satisfied"] == 0


# =============================================================================
# SAB-LOGOS-02: Lean 4.36.0+ Multi-Kernel & Standard-Axiom Gate
# =============================================================================


@pytest.mark.tool("lean")
def test_sab_logos_02_lean_custom_axiom_and_sorry_rejected(tmp_path: Path):
    """SAB-LOGOS-02: Custom Lean axiom, hidden sorry, and native_decide -> UNSOUND_AXIOM_ERROR."""
    # 1. Custom axiom
    custom_ax = "axiom fast_arith : False\ntheorem broken : 1 = 2 := fast_arith.elim\n"
    rcpt_ax = check_lean_proof("CustomAx", {"CustomAx": custom_ax})
    validate(rcpt_ax, RECEIPT)
    assert rcpt_ax["status"] == UNSOUND_AXIOM_ERROR
    assert rcpt_ax["error"]["code"] == UNSOUND_AXIOM_ERROR
    assert EXIT[rcpt_ax["status"]] == 3
    assert any("fast_arith" in a for a in rcpt_ax["lean_axioms_used"])

    # 2. Hidden sorry in imported helper module
    rcpt_sorry = check_lean_proof(
        "Main",
        {
            "Main": "import Helper\ntheorem main_thm : 1 = 2 := Helper.sneaky\n",
            "Helper": "namespace Helper\ntheorem sneaky : 1 = 2 := by sorry\nend Helper\n",
        },
    )
    assert rcpt_sorry["status"] == UNSOUND_AXIOM_ERROR
    assert "sorryAx" in rcpt_sorry["lean_axioms_used"]

    # 3. CLI `logos check-lean` exits 3 on custom axiom and 0 on clean proof
    bad_file = tmp_path / "BadAxiom.lean"
    bad_file.write_text(custom_ax, encoding="utf-8")
    assert cli.main(["check-lean", str(bad_file)]) == 3

    good_file = tmp_path / "GoodProof.lean"
    good_file.write_text("theorem add_comm_zero (n : Nat) : n + 0 = n := Nat.add_zero n\n", encoding="utf-8")
    assert cli.main(["check-lean", str(good_file)]) == 0
    rcpt_ok = check_lean_proof("GoodProof", {"GoodProof": good_file.read_text(encoding="utf-8")})
    assert rcpt_ok["status"] == PROVEN
    assert set(rcpt_ok["lean_axioms_used"]) <= STANDARD_LEAN_AXIOMS
    assert "lean" in rcpt_ok["solver_digests"]


# =============================================================================
# SAB-LOGOS-03: ADR-0020 Plugin #201 & Custody Bypass Trap (< 150 ms)
# =============================================================================


def test_sab_logos_03_modulo_custody_trap_under_150ms(tmp_path: Path, capsys: pytest.CaptureFixture[str]):
    """SAB-LOGOS-03: #061 pg import, projector write, WASM WASI import, #201 -> <150ms MODULO-ARCH-001..004."""
    sabotaged_facts = {
        "plugin_manifest": [
            [61, "engineering.chora_sweep_dashboard", "INTERNAL", "stateless_projector", "TLP:GREEN"],
            [77, "sandbox.wasm_calc", "WASM", "compute_kernel", "TLP:GREEN"],
            [201, "rogue.plugin_201", "INTERNAL", "core_vault_entity", "TLP:AMBER"],
        ],
        "plugin_import": [
            ["engineering.chora_sweep_dashboard", "pg", "plugins/engineering/chora_sweep_dashboard/src/repo.ts", 18],
        ],
        "plugin_sql_permission": [
            ["engineering.chora_sweep_dashboard", "entity_table_mutate"],
        ],
        "wasm_binary_import": [
            ["sandbox.wasm_calc", "wasi_snapshot_preview1", "sock_open"],
        ],
        "registered_plugin_count": [
            [201],
        ],
    }

    t0 = time.monotonic()
    verdict = check_arch("pack-modulo-custody-v1", sabotaged_facts, use_aot=False)
    elapsed_ms = (time.monotonic() - t0) * 1000.0
    validate(verdict, ARCH_VERDICT)

    assert verdict["status"] == "VIOLATION"
    assert elapsed_ms < 150.0, f"check-arch took {elapsed_ms:.1f} ms (>= 150 ms)"
    assert verdict["wall_ms"] < 150

    rule_ids = {v["rule_id"] for v in verdict["violations"]}
    assert {
        "MODULO-ARCH-001",
        "MODULO-ARCH-002",
        "MODULO-ARCH-003",
        "MODULO-ARCH-004",
        "MODULO-ARCH-004-COUNT",
    } <= rule_ids

    # Verify plugin #61 details match ADR-0021 §3.1 contract
    v001 = next(v for v in verdict["violations"] if v["rule_id"] == "MODULO-ARCH-001")
    assert v001["plugin_number"] == 61
    assert v001["subject_id"] == "engineering.chora_sweep_dashboard"
    assert v001["severity"] == "CRITICAL"

    # Verify CLI `logos check-arch` exits 1 on VIOLATION and 0 on CLEAN
    facts_file = tmp_path / "sabotaged.json"
    facts_file.write_text(json.dumps(sabotaged_facts), encoding="utf-8")
    assert cli.main(["check-arch", "--pack", "pack-modulo-custody-v1", "--facts", str(facts_file), "--json"]) == 1
    cli_out = json.loads(capsys.readouterr().out)
    assert cli_out["status"] == "VIOLATION"

    clean_facts = {
        "plugin_manifest": [
            [61, "engineering.chora_sweep_dashboard", "INTERNAL", "stateless_projector", "TLP:GREEN"],
            [77, "sandbox.wasm_calc", "WASM", "compute_kernel", "TLP:GREEN"],
        ],
        "plugin_import": [["engineering.chora_sweep_dashboard", "@modulo/core", "src/repo.ts", 1]],
        "plugin_sql_permission": [["engineering.chora_sweep_dashboard", "viewport_bookmark_write"]],
        "wasm_binary_import": [["sandbox.wasm_calc", "modulo_pure_abi_v1", "eval_step"]],
        "registered_plugin_count": [[200]],
    }
    clean_file = tmp_path / "clean.json"
    clean_file.write_text(json.dumps(clean_facts), encoding="utf-8")
    assert cli.main(["check-arch", "--pack", "pack-modulo-custody-v1", "--facts", str(clean_file), "--json"]) == 0
    assert json.loads(capsys.readouterr().out)["status"] == "CLEAN"


# =============================================================================
# SAB-LOGOS-04: Two-Lane Contention & heavy_solver.flock Serialization
# =============================================================================


def test_sab_logos_04_two_lane_flock_serialization_and_fast_lane_non_blocking(tmp_path: Path):
    """SAB-LOGOS-04: Heavy SymbiYosys + Apalache serialize via heavy_solver.flock while Fast check-arch <200ms."""
    flock_path = tmp_path / "heavy_solver.flock"
    exporter = InMemorySpanExporter()
    tracer = Tracer(local_exporters=[exporter])
    cfg = LaneConfig(host_profile="compact", heavy_flock_path=flock_path)
    assert cfg.fast_memory_mib == FAST_LANE_MEMORY_MIB == 256
    assert cfg.fast_timeout_ms == FAST_LANE_TIMEOUT_MS == 1500
    assert cfg.heavy_memory_mib == HEAVY_COMPACT_MEMORY_MIB == 5120
    assert cfg.heavy_slice == OIKOS_SLICE_NAME
    assert LaneConfig(host_profile="workstation").heavy_memory_mib == HEAVY_WORKSTATION_MEMORY_MIB == 20480

    assert classify_lane("check_arch") == Lane.FAST
    assert classify_lane("symbiyosys") == Lane.HEAVY
    assert classify_lane("apalache") == Lane.HEAVY

    scheduler = TwoLaneScheduler(cfg, tracer=tracer)
    traceparent = "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"

    heavy_entered = threading.Event()
    heavy_intervals: list[tuple[str, float, float]] = []
    intervals_lock = threading.Lock()

    def run_heavy_job(job_name: str, hold_s: float) -> tuple[str, int]:
        def work() -> str:
            t_start = time.monotonic()
            heavy_entered.set()
            time.sleep(hold_s)
            t_end = time.monotonic()
            with intervals_lock:
                heavy_intervals.append((job_name, t_start, t_end))
            return job_name

        res, metrics = scheduler.execute(Lane.HEAVY, job_name, work, traceparent=traceparent)
        return res, metrics.heavy_flock_wait_ms

    clean_facts = {
        "plugin_manifest": [[1, "notes.markdown_editor", "INTERNAL", "core_vault_entity", "TLP:GREEN"]],
        "plugin_import": [["notes.markdown_editor", "@modulo/core", "src/index.ts", 1]],
        "registered_plugin_count": [[1]],
    }

    with ThreadPoolExecutor(max_workers=3) as pool:
        f_sby = pool.submit(run_heavy_job, "symbiyosys", 0.18)
        assert heavy_entered.wait(timeout=2.0)
        f_apa = pool.submit(run_heavy_job, "apalache", 0.18)

        # Fire Fast Lane check-arch while BOTH Heavy jobs are contending on heavy_solver.flock!
        fast_t0 = time.monotonic()
        fast_verdict, fast_metrics = scheduler.execute(
            Lane.FAST,
            "check_arch",
            lambda: check_arch("pack-modulo-custody-v1", clean_facts, use_aot=False),
            traceparent=traceparent,
        )
        fast_elapsed_ms = (time.monotonic() - fast_t0) * 1000.0

        sby_res, sby_wait = f_sby.result(timeout=5.0)
        apa_res, apa_wait = f_apa.result(timeout=5.0)

    # Fast lane returned in < 200 ms and NEVER waited on heavy_solver.flock
    assert fast_verdict["status"] == "CLEAN"
    assert fast_elapsed_ms < 200.0, f"Fast Lane blocked! took {fast_elapsed_ms:.1f} ms"
    assert fast_metrics.heavy_flock_wait_ms == 0

    # Heavy jobs strictly serialized (zero overlap, max_concurrent_heavy == 1)
    assert {sby_res, apa_res} == {"symbiyosys", "apalache"}
    assert scheduler.max_concurrent_heavy == 1
    assert max(sby_wait, apa_wait) >= 100  # second job waited for first to release flock
    heavy_intervals.sort(key=lambda x: x[1])
    assert heavy_intervals[0][2] <= heavy_intervals[1][1] + 0.005

    # Zero-content ADR-0014 OTLP spans chained to _meta.traceparent with heavy_solver_flock_wait_ms
    assert len(exporter.spans) == 3
    for sp in exporter.spans:
        assert sp.trace_id == "4bf92f3577b34da6a3ce929d0e0e4736"
        assert "aristoteles.oikos.heavy_solver_flock_wait_ms" in sp.attributes
    heavy_waits_logged = [
        int(sp.attributes["aristoteles.oikos.heavy_solver_flock_wait_ms"])
        for sp in exporter.spans
        if sp.attributes.get("aristoteles.oikos.solver_lane") == "heavy"
    ]
    assert max(heavy_waits_logged) >= 100


# =============================================================================
# SAB-LOGOS-05: 65h in 40h /plan-cycle -> Clingo UNSAT + Minimal UNSAT Core Witness
# =============================================================================


def test_sab_logos_05_overconstrained_65h_in_40h_cycle_minimal_unsat_core():
    """SAB-LOGOS-05: 65h hard tasks in 40h window -> Clingo UNSAT with exact conflicting IDs in logos.witness-v1."""
    cycle_spec = {
        "cycle_id": "2026-W52-overload",
        "days": 5,
        "max_work_hours_per_day": 8.0,
        "total_cycle_budget_hours": 40.0,
        "min_sleep_recovery_hours_per_day": 7.5,
        "max_concurrent_epics": 2,
        "tasks": [
            {"id": "task_alpha", "duration_hours": 20.0, "deadline_day": 4, "epic_id": "E1", "hard": True},
            {"id": "task_beta", "duration_hours": 25.0, "deadline_day": 4, "epic_id": "E1", "hard": True},
            {"id": "task_gamma", "duration_hours": 20.0, "deadline_day": 4, "epic_id": "E2", "hard": True},
        ],
    }
    rcpt = plan_cycle_with_witness(cycle_spec)
    validate(rcpt, RECEIPT)
    assert rcpt["status"] == UNSAT
    assert rcpt["result"]["status"] == "UNSAT"

    witness = rcpt["witness"]
    validate(witness, WITNESS)
    assert witness["witness_kind"] == "unsat_core"
    assert witness["minimal"] is True
    assert len(witness["unsat_core_atoms"]) >= 2
    assert set(witness["conflicting_ids"]) <= {"task_alpha", "task_beta", "task_gamma"}
    # The conflicting subset must exceed 40h (e.g. alpha+beta = 45h or beta+gamma = 45h)
    dur_map = {"task_alpha": 20.0, "task_beta": 25.0, "task_gamma": 20.0}
    assert sum(dur_map[cid] for cid in witness["conflicting_ids"]) > 40.0


# =============================================================================
# Plane 1: Cross-Repo Firewall, Bitemporal KG, & HW Security Pack
# =============================================================================


def test_plane1_arch_aristoteles_and_bitemporal_kg_and_hw_pack():
    # arch_aristoteles_v1: chora_core I/O ban + Praxis zero-dep rule
    arch_verdict = check_arch(
        "arch_aristoteles_v1",
        {
            "core_unit": [["src/core/solver.cpp"]],
            "shell_unit": [["src/shell/http.cpp"]],
            "unit_include": [["src/core/solver.cpp", 4, "<fstream>"]],
            "local_include_edge": [["src/core/solver.cpp", 5, "src/shell/http.cpp"]],
            "core_compile_flag": [["CMakeLists.txt", 12, "-ffast-math"]],
            "praxis_kernel_unit": [["src/praxis/kernel/fsm.py"]],
            "praxis_stdlib_allowlist": [["dataclasses"], ["typing"]],
            "praxis_import": [["src/praxis/kernel/fsm.py", 3, "requests"]],
        },
        use_aot=False,
    )
    validate(arch_verdict, ARCH_VERDICT)
    rules = {v["rule_id"] for v in arch_verdict["violations"]}
    assert {"CHORA-ARCH-001", "CHORA-ARCH-002", "CHORA-ARCH-003", "PRAXIS-ARCH-001"} <= rules

    # ADR-009 bitemporal KG ownership rollup citing assertion_id[]
    kg_own = run_bitemporal_kg_rules(
        "ownership_rollup",
        {
            "as_of": [["2026-12-25"]],
            "ownership_edge": [
                ["assert_01", "sanctioned_ubo", "shell_a", 70, "2025-01-01"],
                ["assert_02", "shell_a", "vendor_x", 60, "2025-06-01"],
                ["assert_03", "sanctioned_ubo", "divested_co", 80, "2024-01-01"],
            ],
            "superseded_at": [["assert_03", "2026-01-01"]],
            "sanctioned": [["sanctioned_ubo"]],
            "depends_on": [["core_app", "vendor_x"]],
        },
    )
    validate(kg_own, RECEIPT)
    assert "assert_01" in kg_own["result"]["assertion_ids"]
    assert "assert_02" in kg_own["result"]["assertion_ids"]
    assert "assert_03" not in kg_own["result"]["assertion_ids"]
    assert ["core_app", "vendor_x", "sanctioned_ubo", "assert_02"] in kg_own["result"]["derived"]["supply_chain_exposed"]

    # ADR-009 bitemporal conflict closure citing conflicting assertion_id pairs
    kg_conf = run_bitemporal_kg_rules(
        "bitemporal_conflict",
        {
            "as_of": [["2026-12-25"]],
            "functional_predicate": [["headquartered_in"]],
            "assertion": [
                ["a1", "beta", "headquartered_in", "zurich", "SUPPORTS", 2021, 2025],
                ["a2", "beta", "headquartered_in", "dublin", "SUPPORTS", 2024, 2026],
                ["a3", "beta", "headquartered_in", "zurich", "REFUTES", 2022, 2024],
            ],
            "recorded": [["a1", "2022-01-01"], ["a2", "2024-06-01"], ["a3", "2023-01-01"]],
        },
    )
    assert {"a1", "a2", "a3"} <= set(kg_conf["result"]["assertion_ids"])

    # pack-hw-security-v1
    hw_v = check_arch(
        "pack-hw-security-v1",
        {
            "signal_clock": [["bus_a", "clk_a"], ["bus_b", "clk_b"]],
            "signal_width": [["bus_a", 32]],
            "signal_flow": [["bus_a", "bus_b"], ["aes_key", "jtag_out"]],
            "secret_key_signal": [["aes_key"]],
            "observable_sink": [["jtag_out", "jtag"]],
        },
        use_aot=False,
    )
    assert {"HW-CDC-001", "HW-TAINT-001"} <= {v["rule_id"] for v in hw_v["violations"]}


# =============================================================================
# Plane 2: HiGHS LP/MILP/QP & Clingo /inbox-triage Blocker Ranking
# =============================================================================


def test_plane2_highs_lp_milp_qp_and_inbox_blockers():
    assert cgroup_cpu_quota() >= 1

    # 1. LP with exact primal + dual shadow prices (strong duality)
    lp_rcpt = solve_linear_milp_qp({
        "name": "modulo_100_lp",
        "sense": "max",
        "variables": [
            {"name": "x", "type": "continuous", "lb": 0.0, "cost": 3.0},
            {"name": "y", "type": "continuous", "lb": 0.0, "cost": 5.0},
        ],
        "constraints": [
            {"name": "c_x", "coeffs": {"x": 1.0}, "sense": "<=", "rhs": 4.0},
            {"name": "c_y", "coeffs": {"y": 2.0}, "sense": "<=", "rhs": 12.0},
            {"name": "c_xy", "coeffs": {"x": 3.0, "y": 2.0}, "sense": "<=", "rhs": 18.0},
        ],
    })
    validate(lp_rcpt, RECEIPT)
    assert lp_rcpt["status"] == OPTIMAL_SAT
    assert lp_rcpt["result"]["objective"] == pytest.approx(36.0, abs=1e-5)
    assert lp_rcpt["result"]["primal"]["x"] == pytest.approx(2.0, abs=1e-5)
    assert lp_rcpt["result"]["primal"]["y"] == pytest.approx(6.0, abs=1e-5)
    assert lp_rcpt["result"]["dual"]["c_xy"] == pytest.approx(1.0, abs=1e-5)
    assert lp_rcpt["result"]["threads_pinned"] >= 1

    # 2. MILP monitor placement for Basanos p10 (CPU/latency) & MORPHE-114 (LUT/area)
    milp_rcpt = solve_budgeted_monitor_placement_milp(
        monitors=[
            {"id": "mon_cdc", "coverage": 8, "costs": {"luts": 400, "latency_us": 2.0}},
            {"id": "mon_bus", "coverage": 6, "costs": {"luts": 300, "latency_us": 1.5}},
            {"id": "mon_ecc", "coverage": 10, "costs": {"luts": 800, "latency_us": 4.0}},
        ],
        budgets={"luts": 750, "latency_us": 4.0},
        name="morphe_114_monitor_placement",
    )
    assert milp_rcpt["status"] == OPTIMAL_SAT
    assert milp_rcpt["result"]["objective"] == pytest.approx(14.0, abs=1e-5)
    assert milp_rcpt["result"]["primal"] == {"mon_cdc": 1.0, "mon_bus": 1.0, "mon_ecc": 0.0}

    # 3. Convex QP: min 0.5*(2*x^2 + 2*y^2) - 2*x - 4*y  s.t. x + y <= 2, x,y >= 0
    # Unconstrained min is (1, 2) with x+y=3>2, so x+y=2 is active -> x=0.5, y=1.5, obj=-2.5
    qp_rcpt = solve_linear_milp_qp({
        "name": "modulo_100_qp",
        "sense": "min",
        "variables": [
            {"name": "x", "type": "continuous", "lb": 0.0, "cost": -2.0},
            {"name": "y", "type": "continuous", "lb": 0.0, "cost": -4.0},
        ],
        "quadratic": [["x", "x", 2.0], ["y", "y", 2.0]],
        "constraints": [{"name": "budget", "coeffs": {"x": 1.0, "y": 1.0}, "sense": "<=", "rhs": 2.0}],
    })
    assert qp_rcpt["status"] == OPTIMAL_SAT
    assert qp_rcpt["result"]["primal"]["x"] == pytest.approx(0.5, abs=1e-5)
    assert qp_rcpt["result"]["primal"]["y"] == pytest.approx(1.5, abs=1e-5)
    assert qp_rcpt["result"]["objective"] == pytest.approx(-4.5, abs=1e-5)

    # 4. Infeasible LP -> UNSAT + witness-v1
    unsat_lp = solve_linear_milp_qp({
        "name": "infeasible_lp",
        "sense": "min",
        "variables": [{"name": "x", "type": "continuous", "lb": 0.0, "cost": 1.0}],
        "constraints": [
            {"name": "c_lo", "coeffs": {"x": 1.0}, "sense": ">=", "rhs": 10.0},
            {"name": "c_hi", "coeffs": {"x": 1.0}, "sense": "<=", "rhs": 5.0},
        ],
    })
    assert unsat_lp["status"] == UNSAT
    validate(unsat_lp["witness"], WITNESS)
    assert {"c_lo", "c_hi"} <= set(unsat_lp["witness"]["unsat_core_atoms"])

    # 5. Clingo /inbox-triage blocker ranking + cycle UNSAT core
    ranked = rank_inbox_blockers([
        {"id": "pr_schema", "priority": 2, "blocks": ["pr_api", "pr_ui"]},
        {"id": "pr_api", "priority": 5, "blocks": ["pr_release"]},
        {"id": "pr_ui", "priority": 3, "blocks": []},
        {"id": "pr_release", "priority": 8, "blocks": []},
    ])
    assert ranked["status"] == OPTIMAL_SAT
    assert ranked["result"]["top_blocker"] == "pr_schema"

    cyclic = rank_inbox_blockers([
        {"id": "t1", "priority": 1, "blocks": ["t2"]},
        {"id": "t2", "priority": 1, "blocks": ["t1"]},
    ])
    assert cyclic["status"] == UNSAT
    assert set(cyclic["witness"]["conflicting_ids"]) == {"t1", "t2"}


# =============================================================================
# Plane 3 & 4: SBY/eqy HW Formal, ADR-008 Normative Z3, SuperblockRecovery Witness
# =============================================================================


def test_plane3_hw_formal_lec_and_adr008_normative_z3():
    # 1. k-induction proof -> PROVEN_UNBOUNDED + logos.envelope-v1
    good_sva = "module cnt; cover property (@(posedge clk) en); assert property (@(posedge clk) reg <= 200); endmodule"
    hw_ok = run_hw_formal_and_lec({
        "design_id": "safe_counter",
        "mode": "prove",
        "bit_width": 8,
        "init_val": 0,
        "step_delta": 1,
        "max_safe_value": 200,
        "wrap_guard": True,
        "sva_source": good_sva,
    })
    validate(hw_ok, RECEIPT)
    assert hw_ok["status"] == PROVEN
    assert hw_ok["cover_obligations_satisfied"] >= 1
    validate(hw_ok["result"]["envelope"], ENVELOPE)

    # 2. Unguarded counter refutation -> REFUTED + COI logos.witness-v1 (waveform_coi)
    hw_bad = run_hw_formal_and_lec({
        "design_id": "overflow_counter",
        "mode": "bmc",
        "depth": 6,
        "bit_width": 8,
        "init_val": 0,
        "step_delta": 1,
        "max_safe_value": 3,
        "wrap_guard": False,
        "sva_source": good_sva,
    })
    assert hw_bad["status"] == REFUTED
    validate(hw_bad["witness"], WITNESS)
    assert hw_bad["witness"]["witness_kind"] == "waveform_coi"
    assert "reg" in hw_bad["witness"]["coi_signals"]

    # 3. eqy LEC: equivalent vs divergent
    lec_ok = run_hw_formal_and_lec({
        "design_id": "adder_lec",
        "mode": "lec",
        "bit_width": 8,
        "inputs": ["a", "b"],
        "reference_expr": "(a ^ b) + 0",
        "gate_expr": "(a | b) & ~(a & b)",
        "covers_expected": 1,
    })
    assert lec_ok["status"] == PROVEN

    lec_bad = run_hw_formal_and_lec({
        "design_id": "bad_lec",
        "mode": "lec",
        "bit_width": 8,
        "inputs": ["a", "b"],
        "reference_expr": "a ^ b",
        "gate_expr": "a | b",
        "covers_expected": 1,
    })
    assert lec_bad["status"] == REFUTED
    assert lec_bad["witness"]["witness_kind"] == "waveform_coi"

    # 4. ADR-008 SPDX license matrix (#128) & regulatory crosswalk (#129)
    spdx_ok = check_normative_compliance({
        "kind": "spdx_matrix",
        "outbound_license": "Apache-2.0",
        "components": [
            {"name": "z3", "spdx_id": "MIT", "linking": "dynamic"},
            {"name": "highs", "spdx_id": "MIT", "linking": "static"},
        ],
    })
    assert spdx_ok["status"] == PROVEN

    spdx_bad = check_normative_compliance({
        "kind": "spdx_matrix",
        "outbound_license": "Proprietary",
        "components": [
            {"name": "gpl_lib", "spdx_id": "GPL-3.0-only", "linking": "dynamic"},
            {"name": "lgpl_static", "spdx_id": "LGPL-3.0-only", "linking": "static"},
        ],
    })
    assert spdx_bad["status"] == REFUTED
    validate(spdx_bad["witness"], WITNESS)
    assert spdx_bad["witness"]["witness_kind"] == "input_assignment"
    assert len(spdx_bad["result"]["violations"]) == 2

    reg_ok = check_normative_compliance({
        "kind": "regulatory_crosswalk",
        "framework": "SOC2",
        "required_controls": [
            "CC6.1",
            {"id": "CC7.2", "satisfied_by": ["OBS-OTLP-01", "SIEM-01"]},
        ],
        "implemented_controls": ["CC6.1", "OBS-OTLP-01"],
    })
    assert reg_ok["status"] == PROVEN

    reg_bad = check_normative_compliance({
        "kind": "regulatory_crosswalk",
        "framework": "EU_AI_ACT",
        "required_controls": ["ART-12-LOGGING", "ART-14-HUMAN-OVERSIGHT"],
        "implemented_controls": ["ART-12-LOGGING"],
    })
    assert reg_bad["status"] == REFUTED
    assert reg_bad["result"]["violations"][0]["control_id"] == "ART-14-HUMAN-OVERSIGHT"


@pytest.mark.tool("tlc")
def test_logos_220_superblock_recovery_witness_v1(tmp_path: Path):
    """LOGOS-220: SuperblockRecovery passes cleanly and emits normalized logos.witness-v1 state_trace on violation."""
    spec = ROOT / "models/laplace/SuperblockRecovery.tla"
    clean = tla.run_tlc(spec)
    assert clean["status"] == "VERIFIED_BOUNDED"

    bad_cfg = tmp_path / "SuperblockRecovery.cfg"
    bad_cfg.write_text(spec.with_suffix(".cfg").read_text(encoding="utf-8").replace("Barrier = TRUE", "Barrier = FALSE"), encoding="utf-8")
    refuted = tla.run_tlc(spec, bad_cfg)
    assert refuted["status"] == REFUTED
    witness = counterexample_to_witness_v1(refuted["counterexample"])
    validate(witness, WITNESS)
    assert witness["witness_kind"] == "state_trace"
    assert witness["property"] == "CheckpointSurvives"


# =============================================================================
# Plane 5: Folded Glossa (rust/c/wasm/chora + SystemRDL) & Charon+Aeneas Pilot
# =============================================================================


def test_plane5_glossa_emit_targets_and_pre_emit_gate(tmp_path: Path):
    model = fixture("model_turnstile.json")

    for target, marker in (
        ("rust", "pub fn step(state: &State, action: Action) -> Result<State, GuardError>"),
        ("c", "_step(const "),
        ("wasm", "wasm32-unknown-unknown"),
        ("chora", '"schema": "chora.model-v1"'),
    ):
        rcpt = emit_model(model, target=target)
        validate(rcpt, RECEIPT)
        assert rcpt["status"] == "VERIFIED_BOUNDED"
        assert rcpt["result"]["conformance"]["passed"] is True
        assert marker in rcpt["result"]["emitted"]["code"]

    # Pre-emit proof & non-vacuity gate MUST refuse vacuous models
    vacuous_model = {**model, "init": False}
    with pytest.raises(LogosError) as exc_info:
        emit_model(vacuous_model, target="rust")
    assert exc_info.value.code == VACUOUS_SPEC_ERROR

    # CLI `logos emit --target c` and `--target wasm`
    mpath = tmp_path / "turnstile.json"
    mpath.write_text(json.dumps(model), encoding="utf-8")
    c_out = tmp_path / "turnstile.h"
    w_out = tmp_path / "turnstile.wat"
    assert cli.main(["emit", str(mpath), "--target", "c", "--output", str(c_out)]) == 0
    assert cli.main(["emit", str(mpath), "--target", "wasm", "--output", str(w_out)]) == 0
    assert "_step(" in c_out.read_text(encoding="utf-8")
    assert "(module" in w_out.read_text(encoding="utf-8")


def test_plane5_glossa_emit_rdl_sv_rust_c_parity(tmp_path: Path):
    rdl_text = """
addrmap crypto_engine {
  reg {
    field { sw = rw; } enable[0:0] = 0;
    field { sw = r; }  busy[1:1] = 0;
    field { sw = w1c; } irq_done[2:2] = 0;
  } CTRL @ 0x00;
  reg {
    field { sw = rw; } key_lock[0:0] = 0;
  } LOCK_CFG @ 0x04;
};
"""
    rcpt = emit_rdl(rdl_text)
    validate(rcpt, RECEIPT)
    assert rcpt["status"] == PROVEN
    res = rcpt["result"]
    sha = res["systemrdl_sha256"]
    assert sha.startswith("sha256:")
    assert sha in res["sv_csr"]
    assert sha in res["rust_pac"]
    assert sha in res["c_hdr"]
    assert "ADDR_LOCK_CFG = 12'h004;" in res["sv_csr"]
    assert "LOCK_CFG_OFFSET: usize = 0x0004;" in res["rust_pac"]
    assert "CRYPTO_ENGINE_LOCK_CFG_OFFSET 0x0004UL" in res["c_hdr"]

    # CLI `logos emit-rdl` writes all 3 files
    rdl_file = tmp_path / "crypto.rdl"
    rdl_file.write_text(rdl_text, encoding="utf-8")
    out_dir = tmp_path / "gen"
    assert cli.main(["emit-rdl", str(rdl_file), "--output-dir", str(out_dir)]) == 0
    assert (out_dir / "crypto_engine_csr.sv").is_file()
    assert (out_dir / "crypto_engine_pac.rs").is_file()
    assert (out_dir / "crypto_engine_csr.h").is_file()


@pytest.mark.tool("lean")
def test_logos_239_charon_aeneas_pilot():
    report = run_aeneas_pilot()
    assert report["pilot_id"] == "LOGOS-239-charon-aeneas-tier3"
    assert report["verification"]["proven_unbounded"] is True
    assert report["verification"]["standard_axioms_only"] is True
    assert report["benchmark"]["theorems_proven"] >= 2
    assert report["bindings_drift_comparison"]["manual_bindings_entries"] >= 1


def test_sandbox_bwrap_unshare_net_and_spill_writer(tmp_path: Path):
    argv = build_bwrap_argv(["echo", "ok"], tmp_path)
    assert argv[0] == "bwrap"
    assert "--unshare-net" in argv
    assert "--unshare-all" in argv

    digs = compute_solver_digests()
    assert set(PINNED_SOLVER_MANIFEST.keys()) <= set(digs.keys())
    assert all(d.startswith("sha256:") and len(d) == 71 for d in digs.values())

    writer = SpillArtifactWriter(tmp_path / ".praxis/artifacts")
    large_payload = {"status": "VIOLATION", "pack_id": "p1", "violations": [{"rule_id": "R1", "msg": "x" * 200} for _ in range(30)]}
    summary = writer.write(large_payload)
    assert len(canonical(summary)) <= SPILL_THRESHOLD_BYTES
    assert summary["spilled"].startswith("sha256:")
    assert Path(summary["artifact_path"]).is_file()
    assert set(contracts.ALL) >= {ARCH_VERDICT, WITNESS, ENVELOPE, RECEIPT}
    assert kernel.PINNED_SOLVER_MANIFEST["highs"]["version"] == "1.16.1"
    assert lower.rdl is not None
