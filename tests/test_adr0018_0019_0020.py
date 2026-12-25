"""Verification suite for ADR-0018 (MORPHE-104/110/112), ADR-0019 (OIKOS-104, MODULO-203), and ADR-0020 (200-plugin custody).

Covers:
- SAB-HW-02 (unsynchronized multi-bit bus CDC & async-reset combinational glitches)
- SAB-HW-04 (secret key-to-debug/JTAG/UART/MMIO taint, rare-trigger trojan cones & missing lock bits)
- MORPHE-110 (Z3 worst-case RTL switching envelope -> canonical logos.envelope-v1)
- MORPHE-112 (Clingo ASP + fallback PCB power-tree sequencing & IO voltage compatibility)
- OIKOS-104 (Z3/Datalog policy_reachability_diff: net_none, custody cross-bind, cgroup RAM budget)
- MODULO-203 & SAB-LIFE-05 (Clingo ASP + fallback /plan-cycle scheduler & minimal unsatisfiable core)
- ADR-0020 & SAB-LIFE-03 (Soufflé 2.5 four architectural invariants across all 200 Modulo plugins)
"""

from __future__ import annotations

import copy
from collections import Counter

import pytest
from conftest import claims

from logos.catalog import Catalog
from logos.hw import (
    CHORA_PHYSICS_TEMPLATE,
    HW_ENVELOPE_SCHEMA,
    evaluate_hw_security,
    load_hw_facts_tsv,
    solve_switching_envelope,
    verify_power_tree,
)
from logos.life import CYCLE_PLAN_SCHEMA, plan_cycle
from logos.mcp import server
from logos.mcp.access import CHECK, LOCAL, Caller
from logos.mcp.tools import Service
from logos.modulo_custody import (
    CANONICAL_PLUGINS,
    canonical_catalog_manifests,
    check_modulo_custody,
)
from logos.ops import policy_reachability_diff
from logos.receipt import genuine

# =============================================================================
# ADR-0018 / MORPHE-104: Hardware Security Soufflé 2.5 Pack (SAB-HW-02, SAB-HW-04)
# =============================================================================


@pytest.mark.tool("souffle")
def test_sab_hw_02_multibit_cdc_and_async_reset_glitch_with_souffle_parity(tmp_path):
    """SAB-HW-02: Unsynchronized 16-bit counter crossing clk_axi -> clk_sensor (even with bare 2-FF)
    and combinational glitch feeding an async reset net MUST be refuted with live Soufflé 2.5 parity."""
    (tmp_path / "signal_clock.tsv").write_text(
        "axi_cnt_16\tclk_axi\n"
        "sensor_cnt_16\tclk_sensor\n"
        "axi_gray_16\tclk_axi\n"
        "sensor_gray_16\tclk_sensor\n"
        "axi_bad2ff_16\tclk_axi\n"
        "sensor_bad2ff_16\tclk_sensor\n"
        "irq_flag_1b\tclk_axi\n"
        "irq_sync_1b\tclk_sensor\n",
        encoding="utf-8",
    )
    (tmp_path / "signal_width.tsv").write_text(
        "axi_cnt_16\t16\n"
        "axi_gray_16\t16\n"
        "axi_bad2ff_16\t16\n"
        "irq_flag_1b\t1\n",
        encoding="utf-8",
    )
    (tmp_path / "signal_flow.tsv").write_text(
        "axi_cnt_16\tsensor_cnt_16\n"          # VIOLATION: unsynced 16-bit bus
        "axi_gray_16\tsensor_gray_16\n"        # CLEAN: gray-coded multi-bit CDC
        "axi_bad2ff_16\tsensor_bad2ff_16\n"    # VIOLATION: bare two_ff invalid for 16-bit bus!
        "irq_flag_1b\tirq_sync_1b\n"           # CLEAN: two_ff valid for 1-bit signal
        "rst_mux_comb\trst_async_n\n"          # VIOLATION: comb logic -> async reset without bridge
        "rst_mux_clean\trst_synced_n\n",       # CLEAN: protected by reset_sync_bridge
        encoding="utf-8",
    )
    (tmp_path / "cdc_sync_edge.tsv").write_text(
        "axi_gray_16\tsensor_gray_16\tgray\n"
        "axi_bad2ff_16\tsensor_bad2ff_16\ttwo_ff\n"
        "irq_flag_1b\tirq_sync_1b\ttwo_ff\n",
        encoding="utf-8",
    )
    (tmp_path / "comb_logic_output.tsv").write_text("rst_mux_comb\nrst_mux_clean\n", encoding="utf-8")
    (tmp_path / "async_reset_net.tsv").write_text("rst_async_n\nrst_synced_n\n", encoding="utf-8")
    (tmp_path / "async_reset_sink.tsv").write_text(
        "fsm_state_q\trst_async_n\n"
        "dma_ctrl_q\trst_synced_n\n",
        encoding="utf-8",
    )
    (tmp_path / "reset_sync_bridge.tsv").write_text("rst_synced_n\n", encoding="utf-8")

    loaded = load_hw_facts_tsv(tmp_path)
    assert len(loaded["signal_flow"]) == 6

    receipt = evaluate_hw_security(tmp_path, run_souffle=True, require_souffle=True)
    assert genuine(receipt)
    assert receipt["status"] == "REFUTED"
    assert receipt["counterexample"] is not None
    assert claims(receipt)["souffle_parity"] == "VERIFIED_BOUNDED"
    assert claims(receipt)["sab_hw_02_cdc_and_reset_clean"] == "REFUTED"
    assert claims(receipt)["sab_hw_04_noninterference_trojan_lock_clean"] == "VERIFIED_BOUNDED"

    res = receipt["result"]
    assert res["souffle_verified"] is True
    assert res["clean"] is False

    multibit_srcs = {v["src"] for v in res["cdc_multibit_violations"]}
    assert multibit_srcs == {"axi_cnt_16", "axi_bad2ff_16"}
    assert "axi_gray_16" not in multibit_srcs
    assert res["cdc_singlebit_violations"] == []

    glitches = {(v["reg"], v["rst_net"], v["comb_src"]) for v in res["async_reset_glitch_violations"]}
    assert glitches == {("fsm_state_q", "rst_async_n", "rst_mux_comb")}


@pytest.mark.tool("souffle")
def test_sab_hw_04_key_exfiltration_trojan_and_lock_bit_with_souffle_parity():
    """SAB-HW-04: Shadow debug AES key exfiltration to JTAG/UART/MMIO, rare 32-bit trigger trojan
    cone, and missing lock-bit enforcement MUST all be caught with live Soufflé 2.5 parity."""
    facts = {
        "secret_key_signal": [["aes_key_reg_0"], ["otp_root_key"]],
        "signal_flow": [
            # Shadow debug exfiltration chain: aes_key_reg_0 -> scratch_shadow_mux -> jtag_tdo_status
            ["aes_key_reg_0", "scratch_shadow_mux"],
            ["scratch_shadow_mux", "jtag_tdo_status"],
            ["scratch_shadow_mux", "uart_tx_status"],
            # Properly zeroized path: otp_root_key -> zeroize_gate -> mmio_diag_reg (must NOT leak!)
            ["otp_root_key", "zeroize_gate"],
            ["zeroize_gate", "mmio_diag_reg"],
        ],
        "mask_or_zeroize_gate": [["zeroize_gate"]],
        "observable_sink": [
            ["jtag_tdo_status", "jtag"],
            ["uart_tx_status", "uart"],
            ["mmio_diag_reg", "mmio_unpriv"],
        ],
        # Rare 32-bit magic knock trojan cone gating key-exfil mux vs benign 4-bit counter comparator
        "trigger_cone": [
            ["magic_knock_32b_trig", 12, 32],
            ["normal_mode_cmp", 4, 4],
        ],
        "gates_privilege_or_mux": [
            ["magic_knock_32b_trig", "scratch_shadow_mux"],
            ["normal_mode_cmp", "led_mux"],
        ],
        # Missing lock-bit enforcement after secure-boot fuse latch
        "lock_protected_reg": [
            ["pmp_cfg_csr", "secboot_lock_q"],
            ["otp_aperture_csr", "secboot_lock_q"],
        ],
        "reg_write_path": [
            ["mmio_wr_unpriv", "pmp_cfg_csr"],       # VIOLATION: unguarded write!
            ["mmio_wr_checked", "otp_aperture_csr"],  # CLEAN: guarded by secboot_lock_q
        ],
        "write_guarded_by_lock": [
            ["mmio_wr_checked", "otp_aperture_csr", "secboot_lock_q"],
        ],
    }

    receipt = evaluate_hw_security(facts, run_souffle=True, require_souffle=True)
    assert genuine(receipt)
    assert receipt["status"] == "REFUTED"
    assert claims(receipt)["souffle_parity"] == "VERIFIED_BOUNDED"
    assert claims(receipt)["sab_hw_04_noninterference_trojan_lock_clean"] == "REFUTED"

    res = receipt["result"]
    assert res["souffle_verified"] is True
    leaks = {(v["key"], v["sink"], v["port_kind"]) for v in res["key_exfiltration_violations"]}
    assert leaks == {
        ("aes_key_reg_0", "jtag_tdo_status", "jtag"),
        ("aes_key_reg_0", "uart_tx_status", "uart"),
    }
    trojans = {(v["trigger"], v["target"], v["rare_cmp_bits"]) for v in res["rare_trojan_trigger_violations"]}
    assert trojans == {("magic_knock_32b_trig", "scratch_shadow_mux", 32)}
    missing_locks = {(v["writer"], v["reg"], v["lock_bit"]) for v in res["missing_lock_bit_violations"]}
    assert missing_locks == {("mmio_wr_unpriv", "pmp_cfg_csr", "secboot_lock_q")}


@pytest.mark.tool("souffle")
def test_morphe_104_clean_rtl_passes_and_vacuous_rejected():
    clean_facts = {
        "signal_clock": [["bus_src", "clk_axi"], ["bus_dst", "clk_sensor"]],
        "signal_width": [["bus_src", 32]],
        "signal_flow": [["bus_src", "bus_dst"]],
        "cdc_sync_edge": [["bus_src", "bus_dst", "async_fifo"]],
        "lock_protected_reg": [["key_csr", "fuse_lock"]],
        "reg_write_path": [["boot_rom_wr", "key_csr"]],
        "write_guarded_by_lock": [["boot_rom_wr", "key_csr", "fuse_lock"]],
    }
    ok = evaluate_hw_security(clean_facts, run_souffle=True, require_souffle=True)
    assert ok["status"] == "VERIFIED_BOUNDED"
    assert ok["result"]["clean"] is True
    assert ok["result"]["souffle_verified"] is True

    vacuous = evaluate_hw_security({}, run_souffle=False)
    assert vacuous["status"] == "UNKNOWN_OR_TIMEOUT"
    assert vacuous["error"]["code"] == "VACUOUS_SPEC_ERROR"


# =============================================================================
# ADR-0018 / MORPHE-110: Z3 Worst-Case RTL Switching Envelope (logos.envelope-v1)
# =============================================================================


def test_morphe_110_z3_switching_envelope_and_chora_seed():
    rtl_spec = {
        "design_id": "morphe-aes-gcm-tile-sky130",
        "clock_domain": "clk_core",
        "vdd_nominal_v": 1.80,
        "target_freq_mhz": 250.0,
        "burst_duration_cycles": 64,
        "leakage_current_ma": 2.5,
        "blocks": [
            {"id": "aes_enc_pipe", "capacitance_pf": 180.0, "active_toggle_alpha": 0.55, "idle_toggle_alpha": 0.02},
            {"id": "aes_dec_pipe", "capacitance_pf": 140.0, "active_toggle_alpha": 0.48, "idle_toggle_alpha": 0.02},
            {"id": "ghash_mul", "capacitance_pf": 120.0, "active_toggle_alpha": 0.60, "idle_toggle_alpha": 0.01},
            {"id": "dma_engine", "capacitance_pf": 100.0, "active_toggle_alpha": 0.35, "idle_toggle_alpha": 0.03},
            {"id": "csr_regs", "capacitance_pf": 60.0, "active_toggle_alpha": 0.15, "idle_toggle_alpha": 0.01},
        ],
        # Enc and dec pipes are mutually exclusive in FSM; dma implies csr_regs active; max 3 active blocks
        "mutex_groups": [["aes_enc_pipe", "aes_dec_pipe"]],
        "implications": [["dma_engine", "csr_regs"]],
        "max_concurrent_active": 3,
    }

    receipt = solve_switching_envelope(rtl_spec, timeout_ms=5000)
    assert genuine(receipt)
    assert receipt["status"] == "VERIFIED_BOUNDED"
    env = receipt["result"]
    assert env["schema"] == HW_ENVELOPE_SCHEMA
    assert env["upper_bound_proven"] is True
    assert env["vdd_nominal_v"] == 1.8
    assert env["target_freq_mhz"] == 250.0
    assert env["burst_duration_cycles"] == 64
    assert env["envelope_digest"].startswith("sha256:")

    # Optimal 3 active blocks: aes_enc_pipe (180*0.53 gain) + ghash_mul (120*0.59 gain) + csr_regs (dma needs 2 slots!)
    # Wait: aes_enc_pipe + ghash_mul uses 2 slots; 3rd slot can ONLY be csr_regs (not dma_engine because dma -> csr_regs needs 2 slots,
    # and not aes_dec_pipe because mutex with aes_enc_pipe)!
    assert set(env["worst_case_active_blocks"]) == {"aes_enc_pipe", "ghash_mul", "csr_regs"}

    # Verify exact physics math:
    # C_eff = 180*0.55 + 140*0.02 + 120*0.60 + 100*0.03 + 60*0.15 = 99 + 2.8 + 72 + 3 + 9 = 185.8 pF
    # total_C = 600 pF => alpha = 185.8 / 600 = 0.309667
    # I_dyn = 185.8 * 1.8 * 250 * 1e-3 = 83.61 mA; I_peak = 83.61 + 2.5 = 86.11 mA
    assert env["max_burst_toggle_alpha"] == pytest.approx(185.8 / 600.0, abs=1e-5)
    assert env["peak_current_ma"] == pytest.approx(86.11, abs=1e-3)

    # Check Chora seed payload
    seed = env["chora_physics_seed"]
    assert seed["template"] == CHORA_PHYSICS_TEMPLATE
    assert seed["logos_envelope_ref"] == env["envelope_digest"]
    assert seed["clock_domain"]["max_burst_toggle_alpha"] == env["max_burst_toggle_alpha"]
    assert seed["pdn_network"]["vdd_nominal_v"] == 1.8

    # Budget exceedance produces REFUTED with counterexample
    over = solve_switching_envelope({**rtl_spec, "max_allowable_current_ma": 50.0})
    assert over["status"] == "REFUTED"
    assert over["counterexample"] is not None

    # Zero-guess physical parameter contract (missing vdd_nominal_v -> NEEDS_PARAMETERS)
    missing = solve_switching_envelope({k: v for k, v in rtl_spec.items() if k != "vdd_nominal_v"})
    assert missing["status"] == "UNKNOWN_OR_TIMEOUT"
    assert missing["error"]["code"] == "NEEDS_PARAMETERS"


# =============================================================================
# ADR-0018 / MORPHE-112: Clingo ASP PCB Power-Tree & IO Compatibility Solver
# =============================================================================


def test_morphe_112_power_tree_clingo_and_fallback_parity():
    valid_tree = {
        "name": "fpga_carrier_rev2",
        "rails": [
            {"id": "VIN_5V", "voltage_v": 5.0, "max_current_ma": 2000.0, "load_current_ma": 100.0},
            {"id": "VDD_3V3", "voltage_v": 3.3, "parent": "VIN_5V", "max_current_ma": 1200.0, "load_current_ma": 300.0},
            {"id": "VDD_1V8", "voltage_v": 1.8, "parent": "VDD_3V3", "max_current_ma": 600.0, "load_current_ma": 200.0},
            {"id": "VDD_CORE_1V0", "voltage_v": 1.0, "parent": "VDD_1V8", "max_current_ma": 300.0, "load_current_ma": 150.0},
        ],
        "sequencing_rules": [
            {"before": "VDD_1V8", "after": "VDD_CORE_1V0", "strict": True, "reason": "FPGA IO before core"},
        ],
        "proposed_sequence": ["VIN_5V", "VDD_3V3", "VDD_1V8", "VDD_CORE_1V0"],
        "io_crossings": [
            {"net": "SPI_MOSI_SHIFTED", "src_rail": "VDD_3V3", "dst_rail": "VDD_1V8", "level_shifter": True},
            {"net": "I2C_SDA_3V3", "src_rail": "VDD_3V3", "dst_rail": "VDD_3V3"},
        ],
    }

    r_clingo = verify_power_tree(valid_tree, use_clingo=True)
    r_fallback = verify_power_tree(valid_tree, use_clingo=False)
    assert genuine(r_clingo) and genuine(r_fallback)
    assert r_clingo["status"] == "VERIFIED_BOUNDED"
    assert r_fallback["status"] == "VERIFIED_BOUNDED"
    assert r_clingo["result"]["method"] == "clingo"
    assert r_fallback["result"]["method"] == "exact_fallback"
    assert r_clingo["result"]["solved_stages"] == r_fallback["result"]["solved_stages"]
    assert r_clingo["result"]["solved_stages"] == {
        "VIN_5V": 1,
        "VDD_3V3": 2,
        "VDD_1V8": 3,
        "VDD_CORE_1V0": 4,
    }

    # Unshifted 3.3V -> 1.8V overvoltage & 1.8V -> 3.3V V_IH under-drive + invalid sequencing order
    bad_tree = copy.deepcopy(valid_tree)
    bad_tree["proposed_sequence"] = ["VIN_5V", "VDD_1V8", "VDD_3V3", "VDD_CORE_1V0"]  # VDD_1V8 before its parent VDD_3V3!
    bad_tree["io_crossings"] = [
        {"net": "UART_TX_UNSHIFTED_3V3_TO_1V8", "src_rail": "VDD_3V3", "dst_rail": "VDD_1V8", "level_shifter": False},
        {"net": "UART_RX_UNSHIFTED_1V8_TO_3V3", "src_rail": "VDD_1V8", "dst_rail": "VDD_3V3", "level_shifter": False},
    ]
    bad_c = verify_power_tree(bad_tree, use_clingo=True)
    bad_f = verify_power_tree(bad_tree, use_clingo=False)
    assert bad_c["status"] == "REFUTED" and bad_f["status"] == "REFUTED"
    assert bad_c["result"]["io_violations"] == bad_f["result"]["io_violations"]
    assert bad_c["result"]["sequencing_violations"] == bad_f["result"]["sequencing_violations"]
    io_pairs = {(v["net"], v["kind"]) for v in bad_c["result"]["io_violations"]}
    assert ("UART_TX_UNSHIFTED_3V3_TO_1V8", "overvoltage_unshifted") in io_pairs
    assert ("UART_RX_UNSHIFTED_1V8_TO_3V3", "vih_margin_violation") in io_pairs
    assert len(bad_c["result"]["sequencing_violations"]) >= 1

    # Cyclic rail sequencing dependency -> UNSAT
    cyclic = {
        "rails": [
            {"id": "R1", "voltage_v": 3.3},
            {"id": "R2", "voltage_v": 1.8},
        ],
        "sequencing_rules": [
            {"before": "R1", "after": "R2", "strict": True},
            {"before": "R2", "after": "R1", "strict": True},
        ],
    }
    cyc_c = verify_power_tree(cyclic, use_clingo=True)
    cyc_f = verify_power_tree(cyclic, use_clingo=False)
    assert cyc_c["status"] == "REFUTED" and cyc_f["status"] == "REFUTED"
    assert cyc_c["result"]["sequencing_satisfiable"] is False
    assert cyc_f["result"]["sequencing_satisfiable"] is False
    assert len(cyc_c["result"]["dependency_cycle"]) >= 3


# =============================================================================
# ADR-0019 / OIKOS-104: Z3/Datalog Policy Reachability Diff
# =============================================================================


def _oikos_baseline_policy() -> dict:
    return {
        "host_profile": "oikos_compact_16gb_noswap",
        "physical_ram_mib": 16384,
        "swap_enabled": False,
        "min_headroom_mib": 1024,
        "cgroup_slices": {
            "oikos-core.slice": {"memory_low_mib": 1024, "memory_max_mib": 1536},
            "modulo-plane.slice": {"memory_low_mib": 2560, "memory_max_mib": 3584},
            "praxis-cells.slice": {"memory_max_mib": 5120},
            "oikos-solvers.slice": {"memory_max_mib": 5120},
        },
        "sandboxes": [
            {
                "id": "audit-enclave-cell",
                "custody_tier": "engagement_airgap",
                "network": "none",
                "llm_egress": "blocked",
                "mounts": [{"host_path": "/var/lib/oikos/custody/engagement_01", "custody_tier": "engagement_airgap", "mode": "rw"}],
            },
            {
                "id": "pdk-eda-cell",
                "custody_tier": "pdk_nda_airgap",
                "network": "none",
                "llm_egress": "blocked",
                "mounts": [{"host_path": "/var/lib/oikos/custody/pdk_nda", "custody_tier": "pdk_nda_airgap", "mode": "ro"}],
            },
            {
                "id": "modulo-vault",
                "custody_tier": "personal_vault",
                "network": "local_loopback_only",
                "llm_egress": "local_weights_only",
                "mounts": [{"host_path": "/var/lib/oikos/custody/personal_vault", "custody_tier": "personal_vault", "mode": "rw"}],
            },
            {
                "id": "eng-mirror-cell",
                "custody_tier": "internal_eng",
                "network": "wan",
                "sockets": [{"zone": "wan", "port": 443}],
                "mounts": [{"host_path": "/var/lib/oikos/work/internal_eng", "custody_tier": "internal_eng", "mode": "rw"}],
            },
        ],
    }


def test_oikos_104_policy_reachability_diff_safe_and_violations():
    baseline = _oikos_baseline_policy()

    # Safe proposal: tighten praxis-cells by 512 MiB and give it to oikos-solvers (still 15360 + 1024 == 16384)
    safe_prop = copy.deepcopy(baseline)
    safe_prop["cgroup_slices"]["praxis-cells.slice"]["memory_max_mib"] = 4608
    safe_prop["cgroup_slices"]["oikos-solvers.slice"]["memory_max_mib"] = 5632

    ok = policy_reachability_diff(baseline, safe_prop)
    assert genuine(ok)
    assert ok["status"] == "VERIFIED_BOUNDED"
    assert ok["result"]["safe_to_apply"] is True
    assert ok["result"]["delta"]["cgroup_deltas"]["oikos-solvers.slice"]["delta_mib"] == 512

    # Violation 1: net_none sandbox reaches WAN via shared netns / proxy bridge + direct LAN socket
    net_leak = copy.deepcopy(baseline)
    net_leak["sandboxes"][0]["share_netns_with"] = "eng-mirror-cell"  # transitive WAN reachability!
    net_leak["sandboxes"][1]["sockets"] = [{"zone": "lan", "port": 5432}]
    r_net = policy_reachability_diff(baseline, net_leak)
    assert r_net["status"] == "REFUTED"
    assert claims(r_net)["net_none_socket_isolation"] == "REFUTED"
    leaked = {(v["sandbox"], v["zone"]) for v in r_net["result"]["net_none_violations"]}
    assert ("audit-enclave-cell", "wan") in leaked
    assert ("pdk-eda-cell", "lan") in leaked

    # Violation 2: engagement_airgap + personal_vault cross-bind & cloud LLM egress on personal_vault
    cross_bind = copy.deepcopy(baseline)
    cross_bind["sandboxes"][0]["mounts"].append({
        "host_path": "/var/lib/oikos/custody/personal_vault",
        "custody_tier": "personal_vault",
        "mode": "ro",
    })
    cross_bind["sandboxes"][2]["llm_egress"] = "cloud_api"
    r_mount = policy_reachability_diff(baseline, cross_bind)
    assert r_mount["status"] == "REFUTED"
    assert claims(r_mount)["custody_mount_non_interference"] == "REFUTED"
    kinds = {v["kind"] for v in r_mount["result"]["cross_bind_violations"]}
    assert "same_sandbox_cross_bind" in kinds
    assert "shared_path_cross_bind" in kinds
    assert any(v["reason"] == "cloud_llm_egress" for v in r_mount["result"]["custody_egress_violations"])

    # Violation 3: cgroup slice sum + headroom exceeds physical RAM (16384 MiB)
    oom_prop = copy.deepcopy(baseline)
    oom_prop["cgroup_slices"]["oikos-solvers.slice"]["memory_max_mib"] = 8192  # total 18432 > 16384!
    r_oom = policy_reachability_diff(baseline, oom_prop)
    assert r_oom["status"] == "REFUTED"
    assert claims(r_oom)["cgroup_memory_within_physical_ram"] == "REFUTED"
    assert r_oom["result"]["cgroup_violations"][0]["overshoot_mib"] == (18432 + 1024) - 16384


# =============================================================================
# ADR-0019 / MODULO-203 & SAB-LIFE-05: Clingo /plan-cycle Scheduler & MUS
# =============================================================================


def test_modulo_203_valid_cycle_plan_clingo_and_fallback_parity():
    spec = {
        "cycle_id": "2026-W52",
        "days": 5,
        "max_work_hours_per_day": 8.0,
        "total_cycle_budget_hours": 40.0,
        "min_sleep_recovery_hours_per_day": 7.5,
        "max_concurrent_epics": 2,
        "circadian_deep_work_windows": [{"day": "all", "start_hour": 8.0, "end_hour": 12.0}],
        "hard_commitments": [
            {"id": "standup_mon", "day": 0, "start_hour": 13.0, "end_hour": 14.0},
            {"id": "review_wed", "day": 2, "start_hour": 14.0, "end_hour": 16.0},
        ],
        "tasks": [
            {"id": "t_spec", "duration_hours": 6.0, "deadline_day": 1, "epic_id": "WAVE1-CHORA-LOGOS", "requires_deep_work": True},
            {"id": "t_impl", "duration_hours": 10.0, "deadline_day": 4, "epic_id": "WAVE1-CHORA-LOGOS", "depends_on": ["t_spec"], "requires_deep_work": True},
            {"id": "t_audit", "duration_hours": 12.0, "deadline_day": 4, "epic_id": "BASANOS-WAVE-A", "requires_deep_work": False},
        ],
    }

    r_clingo = plan_cycle(spec, use_clingo=True)
    r_fallback = plan_cycle(spec, use_clingo=False)
    assert genuine(r_clingo) and genuine(r_fallback)
    assert r_clingo["status"] == "VERIFIED_BOUNDED"
    assert r_fallback["status"] == "VERIFIED_BOUNDED"
    assert r_clingo["result"]["schema"] == CYCLE_PLAN_SCHEMA
    assert r_clingo["result"]["status"] == "OPTIMAL_SAT"
    assert r_fallback["result"]["status"] == "OPTIMAL_SAT"
    assert len(r_clingo["result"]["active_epics"]) == 2

    # Verify DAG ordering: t_spec finishes on or before t_impl starts
    spec_days = [b["day"] for b in r_clingo["result"]["schedule"] if b["id"] == "t_spec"]
    impl_days = [b["day"] for b in r_clingo["result"]["schedule"] if b["id"] == "t_impl"]
    assert max(spec_days) <= min(impl_days)
    # Verify all deep-work blocks stay inside [8.0, 12.0]
    for blk in r_clingo["result"]["schedule"]:
        if blk["is_deep_work"]:
            assert 8.0 <= blk["start_hour"] < blk["end_hour"] <= 12.0
    # Verify sleep floor preserved on every day
    for hrs in r_clingo["result"]["constraints_enforced"]["sleep_hours_preserved_per_day"].values():
        assert hrs >= 7.5


def test_sab_life_05_65h_in_40h_window_returns_unsat_with_minimal_core():
    """SAB-LIFE-05: Submitting 65 hours of hard deadlines into a 40-hour /plan-cycle window
    MUST return status = 'UNSAT' with a verified minimal unsatisfiable core (MUS), never silently
    double-booking or cutting sleep floors."""
    spec = {
        "cycle_id": "2026-W52-sab-life-05",
        "days": 5,
        "max_work_hours_per_day": 8.0,
        "total_cycle_budget_hours": 40.0,
        "min_sleep_recovery_hours_per_day": 7.5,
        "max_concurrent_epics": 2,
        "tasks": [
            {"id": "deadline_a", "duration_hours": 10.0, "deadline_day": 4, "epic_id": "EPIC-1"},
            {"id": "deadline_b", "duration_hours": 10.0, "deadline_day": 4, "epic_id": "EPIC-1"},
            {"id": "deadline_c", "duration_hours": 10.0, "deadline_day": 4, "epic_id": "EPIC-1"},
            {"id": "deadline_d", "duration_hours": 10.0, "deadline_day": 4, "epic_id": "EPIC-2"},
            {"id": "deadline_e", "duration_hours": 10.0, "deadline_day": 4, "epic_id": "EPIC-2"},
            {"id": "deadline_f", "duration_hours": 8.0, "deadline_day": 4, "epic_id": "EPIC-2"},
            {"id": "deadline_g", "duration_hours": 7.0, "deadline_day": 4, "epic_id": "EPIC-2"},
        ],
    }  # 10+10+10+10+10+8+7 = 65.0 hours into 40.0-hour window!

    for use_clingo in (True, False):
        receipt = plan_cycle(spec, use_clingo=use_clingo)
        assert genuine(receipt)
        assert receipt["status"] == "REFUTED"
        res = receipt["result"]
        assert res["status"] == "UNSAT"
        assert res["clingo_schedule_status"] == "UNSAT"
        assert res["schedule"] == []
        assert res["total_requested_hours"] == 65.0
        assert res["cycle_budget_hours"] == 40.0
        assert res["constraints_enforced"]["min_sleep_recovery_hours_per_day"] == 7.5
        assert res["core_minimality_verified"] is True

        mus = res["minimal_unsat_core"]
        assert len(mus) >= 4
        mus_hours = sum(item["duration_hours"] for item in mus)
        # Together the MUS exceeds 40h (UNSAT), and removing ANY single item drops it <= 40h (SAT)!
        assert mus_hours > 40.0
        for item in mus:
            assert mus_hours - item["duration_hours"] <= 40.0
        assert receipt["counterexample"] is not None
        assert receipt["counterexample"]["minimal"] is True


def test_modulo_203_unsat_mus_for_overlap_wip_cap_and_sleep_floor():
    # 1) Overlapping hard commitments among unrelated tasks -> exact 2-item MUS
    overlap_spec = {
        "cycle_id": "overlap-test",
        "days": 5,
        "max_work_hours_per_day": 8.0,
        "min_sleep_recovery_hours_per_day": 7.5,
        "hard_commitments": [
            {"id": "c_morning_a", "day": 1, "start_hour": 9.0, "end_hour": 11.0},
            {"id": "c_morning_b", "day": 1, "start_hour": 10.0, "end_hour": 12.0},
        ],
        "tasks": [
            {"id": "unrelated_1", "duration_hours": 4.0, "deadline_day": 4, "epic_id": "E1"},
            {"id": "unrelated_2", "duration_hours": 4.0, "deadline_day": 4, "epic_id": "E1"},
        ],
    }
    r_ov = plan_cycle(overlap_spec, use_clingo=True)
    assert r_ov["status"] == "REFUTED"
    assert r_ov["result"]["status"] == "UNSAT"
    assert set(r_ov["result"]["minimal_unsat_core_ids"]) == {"c_morning_a", "c_morning_b"}
    assert "hard_commitment_overlap" in r_ov["result"]["violated_constraints"]

    # 2) Three concurrent epics violating max_concurrent_epics <= 2 -> exact 3-item MUS
    wip_spec = {
        "cycle_id": "wip-test",
        "days": 5,
        "max_work_hours_per_day": 8.0,
        "min_sleep_recovery_hours_per_day": 7.5,
        "max_concurrent_epics": 2,
        "tasks": [
            {"id": "e1_a", "duration_hours": 2.0, "epic_id": "EPIC-1"},
            {"id": "e1_b", "duration_hours": 2.0, "epic_id": "EPIC-1"},
            {"id": "e2_a", "duration_hours": 2.0, "epic_id": "EPIC-2"},
            {"id": "e3_a", "duration_hours": 2.0, "epic_id": "EPIC-3"},
        ],
    }
    r_wip = plan_cycle(wip_spec, use_clingo=True)
    assert r_wip["status"] == "REFUTED"
    assert r_wip["result"]["status"] == "UNSAT"
    assert len(r_wip["result"]["minimal_unsat_core"]) == 3
    assert "max_concurrent_epics_exceeded" in r_wip["result"]["violated_constraints"]

    # 3) Attempting to configure max_concurrent_epics > 2 is rejected outright
    bad_wip = plan_cycle({**wip_spec, "max_concurrent_epics": 3}, use_clingo=True)
    assert bad_wip["status"] == "UNKNOWN_OR_TIMEOUT"
    assert bad_wip["error"]["code"] == "INVALID_DOCUMENT"


# =============================================================================
# ADR-0020 & SAB-LIFE-03: 200-Plugin Closed-World Custody Soufflé 2.5 Invariants
# =============================================================================


@pytest.mark.tool("souffle")
def test_adr0020_full_200_canonical_catalog_passes_with_souffle_parity():
    """All 200 canonical ADR-0020 plugins (#001-#200 across 16 packs) pass all 4 invariants with Soufflé 2.5 parity."""
    assert len(CANONICAL_PLUGINS) == 200
    assert [p.number for p in CANONICAL_PLUGINS] == list(range(1, 201))
    pack_counts = Counter(p.pack for p in CANONICAL_PLUGINS)
    assert len(pack_counts) == 16
    assert sum(pack_counts.values()) == 200

    manifests = canonical_catalog_manifests()
    receipt = check_modulo_custody(manifests, run_souffle=True, require_souffle=True)
    assert genuine(receipt)
    assert receipt["status"] == "VERIFIED_BOUNDED"
    assert claims(receipt)["souffle_parity"] == "VERIFIED_BOUNDED"
    assert claims(receipt)["inv1_no_direct_db_fs_bypass"] == "VERIFIED_BOUNDED"
    assert claims(receipt)["inv2_stateless_projector_read_only"] == "VERIFIED_BOUNDED"
    assert claims(receipt)["inv3_wasm_zero_ambient_authority"] == "VERIFIED_BOUNDED"
    assert claims(receipt)["inv4_closure_gate_200_plugins"] == "VERIFIED_BOUNDED"
    assert receipt["result"]["souffle_verified"] is True
    assert receipt["result"]["clean"] is True
    assert receipt["result"]["plugins_checked"] == 200


@pytest.mark.tool("souffle")
def test_adr0020_all_four_invariants_and_sab_life_03_with_souffle_parity():
    """Tests violations of all 4 ADR-0020 architectural invariants simultaneously with live Soufflé 2.5 parity:
    1) SAB-LIFE-03: direct pg, neo4j-driver, and std::fs import bypasses
    2) stateless_projector declaring SQL write permissions
    3) WASM wrong target, unbounded/missing fuel, WASI fs/net imports, outbound network
    4) Plugin #201 closure gate (rejected without amendment, accepted with explicit ADR amendment + ref).
    """
    plugins = [
        # Inv 1 (SAB-LIFE-03): direct pg / neo4j-driver / std::fs import bypass + forbidden enclave access
        {
            "plugin_number": 1,
            "id": "notes.markdown_editor",
            "runtime": {"plugin_type": "INTERNAL"},
            "custody": {
                "role": "core_vault_entity",
                "forbidden_enclaves": ["engagement_airgap"],
                "enclave_access": ["engagement_airgap"],
            },
            "imports": ["pg", "neo4j-driver", "std::fs::read_to_string"],
        },
        # Inv 2: stateless_projector with SQL write permissions (bookmark allowed, sql_insert/pg_write forbidden)
        {
            "plugin_number": 15,
            "id": "knowledge.chora_graph_explorer",
            "runtime": {"plugin_type": "EXTERNAL"},
            "custody": {
                "role": "stateless_projector",
                "permissions": ["core_ops.viewport_bookmark", "sql_insert", "pg_write"],
            },
            "imports": ["@modulo/core"],
        },
        # Inv 3a: WASM wrong target + WASI ambient filesystem/socket imports + outbound network
        {
            "plugin_number": 8,
            "id": "notes.template_engine",
            "runtime": {"plugin_type": "WASM", "wasm_target": "wasm32-wasi", "wasm_fuel_limit": 500_000},
            "custody": {"role": "workflow_operator", "allow_outbound_network": True},
            "imports": ["wasi:filesystem/types", "wasi:sockets/tcp"],
        },
        # Inv 3b: WASM missing fuel limit (unbounded)
        {
            "plugin_number": 14,
            "id": "notes.linter_hygiene",
            "runtime": {"plugin_type": "WASM", "wasm_target": "wasm32-unknown-unknown", "wasm_fuel_limit": None},
            "custody": {"role": "workflow_operator", "allow_outbound_network": False},
            "imports": [],
        },
        # Inv 4: Unapproved Plugin #201
        {
            "plugin_number": 201,
            "id": "sprawl.custom_saas_connector",
            "runtime": {"plugin_type": "EXTERNAL"},
            "custody": {"role": "protocol_bridge"},
            "imports": ["@modulo/core"],
        },
    ]

    receipt = check_modulo_custody(plugins, run_souffle=True, require_souffle=True)
    assert genuine(receipt)
    assert receipt["status"] == "REFUTED"
    c = claims(receipt)
    assert c["souffle_parity"] == "VERIFIED_BOUNDED"
    assert c["inv1_no_direct_db_fs_bypass"] == "REFUTED"
    assert c["inv2_stateless_projector_read_only"] == "REFUTED"
    assert c["inv3_wasm_zero_ambient_authority"] == "REFUTED"
    assert c["inv4_closure_gate_200_plugins"] == "REFUTED"

    res = receipt["result"]
    assert res["souffle_verified"] is True
    assert {v["import"] for v in res["direct_db_fs_bypass_violations"]} == {"pg", "neo4j-driver", "std::fs"}
    assert len(res["cross_enclave_access_violations"]) == 1
    assert {v["permission"] for v in res["stateless_projector_write_violations"]} == {"sql_insert", "pg_write"}
    assert {(v["plugin_id"], v["target"]) for v in res["wasm_target_violations"]} == {
        ("notes.template_engine", "wasm32-wasi"),
    }
    assert {(v["plugin_id"], v["fuel"]) for v in res["wasm_fuel_violations"]} == {
        ("notes.linter_hygiene", -1),
    }
    assert {v["capability"] for v in res["wasm_ambient_authority_violations"]} == {
        "wasi:filesystem",
        "wasi:sockets",
        "outbound_network",
    }
    assert any(
        v["plugin_id"] == "sprawl.custom_saas_connector" and v["plugin_number"] == 201
        for v in res["plugin_201_closure_violations"]
    )

    # Now verify Plugin #201 closure gate ALLOWS an explicitly amended plugin with ADR reference,
    # while STILL rejecting a flag without an explicit ADR reference!
    p201_no_ref = [{
        "plugin_number": 201,
        "id": "amended.quantum_simulator",
        "runtime": {"plugin_type": "EXTERNAL"},
        "custody": {"role": "stateless_projector"},
        "imports": ["@modulo/core"],
        "adr_amendment_approved": True,
        "adr_amendment_ref": "",
    }]
    r_no_ref = check_modulo_custody(p201_no_ref, run_souffle=True, require_souffle=True)
    assert r_no_ref["status"] == "REFUTED"
    assert claims(r_no_ref)["inv4_closure_gate_200_plugins"] == "REFUTED"

    p201_amended = [{
        **p201_no_ref[0],
        "adr_amendment_ref": "ADR-0021",
    }]
    r_amended = check_modulo_custody(p201_amended, run_souffle=True, require_souffle=True)
    assert r_amended["status"] == "VERIFIED_BOUNDED"
    assert r_amended["result"]["clean"] is True
    assert r_amended["result"]["souffle_verified"] is True


# =============================================================================
# MCP Tool Surface Integration & Scope Checks (logos-mcp)
# =============================================================================


def test_mcp_adr0018_0019_0020_tools_and_scopes(tmp_path):
    service = Service(Catalog(), tmp_path / "spill")
    # CHECK-scoped caller can run CHECK tools but not PROVE tools
    check_caller = Caller("oikos-ci", frozenset({CHECK}))

    res_custody = server.run(
        service,
        check_caller,
        "check_modulo_custody",
        {
            "plugins": [{
                "plugin_number": 1,
                "id": "notes.markdown_editor",
                "runtime": {"plugin_type": "INTERNAL"},
                "custody": {"role": "core_vault_entity"},
                "imports": ["pg"],
            }],
            "run_souffle": False,
        },
    )
    assert res_custody["status"] == "REFUTED"

    with pytest.raises(server.ToolError, match="needs the scope"):
        server.run(
            service,
            check_caller,
            "solve_hw_switching_envelope",
            {"rtl_spec": {"vdd_nominal_v": 1.8, "target_freq_mhz": 100.0, "burst_duration_cycles": 8, "blocks": []}},
        )

    with pytest.raises(server.ToolError, match="needs the scope"):
        server.run(
            service,
            check_caller,
            "diff_policy_reachability",
            {"current_policy": {}, "proposed_policy": {}},
        )

    # Full LOCAL caller runs SAB-LIFE-05 through MCP cleanly
    res_cycle = server.run(
        service,
        LOCAL,
        "plan_modulo_cycle",
        {
            "cycle_spec": {
                "cycle_id": "mcp-sab-life-05",
                "days": 5,
                "max_work_hours_per_day": 8.0,
                "total_cycle_budget_hours": 40.0,
                "min_sleep_recovery_hours_per_day": 7.5,
                "tasks": [
                    {"id": f"d{i}", "duration_hours": 13.0, "epic_id": "E1"} for i in range(5)
                ],  # 65h into 40h
            }
        },
    )
    assert res_cycle["status"] == "REFUTED"
