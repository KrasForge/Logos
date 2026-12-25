"""Domain I v3.0 Long-Tail MEV verification suite (MEV-105, MEV-108, MEV-109, SAB-MEV-03, SAB-MEV-04)."""

from __future__ import annotations

import copy
import json
import math

import pytest
from conftest import claims

from logos import mev
from logos.catalog import Catalog
from logos.lower.mev_sizing import lower_mev_sizing_u256
from logos.mcp import server
from logos.mcp.access import CHECK, LOCAL, Caller
from logos.mcp.tools import Service
from logos.mev import (
    ENVELOPE_SCHEMA,
    Q64_96,
    RAY,
    WAD,
    load_mev_facts_tsv,
    match_longtail_mev_archetypes,
    prove_alpha_spec_safety,
    solve_logos_envelope,
)
from logos.receipt import genuine


def _valid_alpha_spec() -> dict:
    """Canonical valid mev.alpha_spec-v1.json from Domain I v3.0 Spec §6 Schema 2."""
    return {
        "schema": "aristoteles.mev.alpha_spec-v1",
        "spec_id": "alpha-base-lt03-20261225-01",
        "source_target_id": "base:0x7f4c8b1029d02a14c891e4f0a83e2b1d45c091a2:0x3ccfd60b",
        "chora_witness_ref": "sha256:" + "9" * 64,
        "chain_id": 8453,
        "numeraire": "0x4200000000000000000000000000000000000006",
        "execution_plan": {
            "flash_venue": "morpho_blue",
            "vault_address": "0x1111111111111111111111111111111111111111",
            "atomic_steps": [
                {"op": "flash_borrow", "asset": "WETH", "amount_var": "$opt_size"},
                {"op": "swap_exact_in", "venue": "aerodrome_cl_pool", "token_in": "WETH", "token_out": "USDC"},
                {
                    "op": "call_target",
                    "to": "0x7f4c8b1029d02a14c891e4f0a83e2b1d45c091a2",
                    "selector": "0x3ccfd60b",
                    "calldata_offset": 0,
                    "calldata_layout": [
                        {"name": "epochId", "offset": 4, "length": 32},
                        {"name": "beneficiary", "offset": 36, "length": 32},
                    ],
                },
                {"op": "swap_all_out", "venue": "univ3_pool_500", "token_in": "COLLAT", "token_out": "WETH"},
                {
                    "op": "assert_post_invariants",
                    "min_net_profit_wei": "4000000000000000",
                    "zero_residual_approvals": True,
                },
            ],
        },
    }


def _two_pool_out(x: int, r1_in: int, r1_out: int, fee1: int, r2_in: int, r2_out: int, fee2: int) -> int:
    g1, g2 = 10_000 - fee1, 10_000 - fee2
    mid = (x * g1 * r1_out) // (r1_in * 10_000 + x * g1)
    return (mid * g2 * r2_out) // (r2_in * 10_000 + mid * g2)


# =============================================================================
# MEV-105: Stratified Souffle 2.5 Archetype Matrix (LT-01..LT-06) & SAB-MEV-03
# =============================================================================


@pytest.mark.tool("souffle")
def test_mev105_matches_all_six_archetypes_with_souffle_parity():
    facts = {
        "external_callable": [
            ["CustomHookPool.swap"],        # LT-01
            ["PublicVault.skimRewards"],    # LT-02
            ["DutchAuction.settleEpoch"],   # LT-03
            ["StaleLender.liquidate"],      # LT-04
            ["AdminPool.setFee"],           # Guarded -> must NOT match LT-01
        ],
        "authz_predicates": [
            ["AdminPool.setFee", "msg.sender == owner"],
        ],
        # LT-01: Modified fork curve / hook drift
        "fork_delta_modified": [["CustomHookPool.swap"], ["AdminPool.setFee"]],
        "writes_reserve_or_fee": [["CustomHookPool.swap"], ["AdminPool.setFee"]],
        # LT-02: Permissionless state crank & skim
        "token_outflow_on_call": [["PublicVault.skimRewards"]],
        "depends_on_accrued_delta": [["PublicVault.skimRewards"]],
        # LT-03: Dutch / decay liquidation
        "time_monotonic_discount": [["DutchAuction.settleEpoch"]],
        "collateral_seize": [["DutchAuction.settleEpoch"]],
        "health_check_gate": [["DutchAuction.settleEpoch"]],
        # LT-04: Oracle lag & OEV boundary
        "reads_external_oracle": [["StaleLender.liquidate", "ChainlinkETHUSD"]],
        "price_lag_window": [["ChainlinkETHUSD"]],
        "mint_or_liquidate": [["StaleLender.liquidate"]],
        # LT-05: Exotic token x standard wrapper
        "token_quirk": [["stRebaseToken", "rebasing"]],
        "held_by_standard_adapter": [["UniV2Pair_stRebase", "stRebaseToken"]],
        "cached_balance_accounting": [["UniV2Pair_stRebase"]],
        # LT-06: Cross-venue fragmented multi-hop
        "chora_csr_cycle": [
            ["cycle_pendle_curve_univ3", 120_000, 3],   # Matches (> 25000, >= 2)
            ["cycle_dust_pool", 5_000, 3],              # Rejected (below floor)
            ["cycle_single_family", 500_000, 1],        # Rejected (< 2 protocol families)
        ],
        "liquidity_floor": [[25_000]],
    }

    receipt = match_longtail_mev_archetypes(facts, run_souffle=True, require_souffle=True)
    assert genuine(receipt)
    assert receipt["status"] == "VERIFIED_BOUNDED"
    assert claims(receipt) == {
        "stratified_pack_evaluation": "VERIFIED_BOUNDED",
        "souffle_parity": "VERIFIED_BOUNDED",
    }
    res = receipt["result"]
    assert res["souffle_verified"] is True
    assert res["pack"] == "pack-longtail-mev-v1.dl"
    assert res["pack_sha256"].startswith("sha256:")

    by_arch = res["by_archetype"]
    assert [m["target"] for m in by_arch["LT-01"]] == ["CustomHookPool.swap"]
    assert [m["target"] for m in by_arch["LT-02"]] == ["PublicVault.skimRewards"]
    assert [m["target"] for m in by_arch["LT-03"]] == ["DutchAuction.settleEpoch"]
    assert [(m["target"], m["detail"]) for m in by_arch["LT-04"]] == [("StaleLender.liquidate", "ChainlinkETHUSD")]
    assert [(m["target"], m["detail"]) for m in by_arch["LT-05"]] == [("UniV2Pair_stRebase", "stRebaseToken")]
    assert [m["target"] for m in by_arch["LT-06"]] == ["cycle_pendle_curve_univ3"]

    # AdminPool.setFee must be transitively guarded and excluded from LT-01 and no_authz_guard
    assert "AdminPool.setFee" in res["transitively_guarded"]
    assert "AdminPool.setFee" not in res["no_authz_guard"]
    # Provenance leaves present for every match
    for match in res["matches"]:
        assert len(match["because"]) >= 1


@pytest.mark.tool("souffle")
def test_sab_mev_03_keeper_disguised_crank_excluded_via_inherited_modifier(tmp_path):
    """SAB-MEV-03: Public harvestAndDistribute() calling _checkKeeper() via base-contract modifier inheritance
    must be transitively guarded, excluded from no_authz_guard, and rejected from LT-02."""
    # Write facts as TSV files to also exercise load_mev_facts_tsv
    (tmp_path / "external_callable.tsv").write_text(
        "HarvestVault.harvestAndDistribute\n"
        "DerivedOverrideVault.harvestAndDistribute\n"
        "DeepCallVault.harvestAndDistribute\n"
        "OpenCrankVault.publicSkim\n",
        encoding="utf-8",
    )
    # Multi-level inheritance: HarvestVault -> KeeperMid -> KeeperBase
    (tmp_path / "contract_inherits.tsv").write_text(
        "HarvestVault\tKeeperMid\n"
        "KeeperMid\tKeeperBase\n",
        encoding="utf-8",
    )
    (tmp_path / "contract_defines.tsv").write_text(
        "HarvestVault\tHarvestVault.harvestAndDistribute\n"
        "OpenCrankVault\tOpenCrankVault.publicSkim\n",
        encoding="utf-8",
    )
    (tmp_path / "has_modifier.tsv").write_text(
        "HarvestVault.harvestAndDistribute\tKeeperBase.onlyKeeper\n"
        "KeeperBase.harvestBase\tKeeperBase.onlyKeeper\n",
        encoding="utf-8",
    )
    (tmp_path / "overrides_fn.tsv").write_text(
        "DerivedOverrideVault.harvestAndDistribute\tKeeperBase.harvestBase\n",
        encoding="utf-8",
    )
    (tmp_path / "modifier_defined_in.tsv").write_text(
        "KeeperBase\tKeeperBase.onlyKeeper\n",
        encoding="utf-8",
    )
    (tmp_path / "modifier_calls.tsv").write_text(
        "KeeperBase.onlyKeeper\tKeeperBase._checkKeeper\n",
        encoding="utf-8",
    )
    (tmp_path / "call_edges.tsv").write_text(
        "DeepCallVault.harvestAndDistribute\tDeepCallVault._internalHarvest\n"
        "DeepCallVault._internalHarvest\tKeeperBase._checkKeeper\n",
        encoding="utf-8",
    )
    (tmp_path / "authz_predicates.tsv").write_text(
        "KeeperBase._checkKeeper\tmsg.sender == keeper\n",
        encoding="utf-8",
    )
    # All four look like LT-02 cranks on surface predicates
    (tmp_path / "token_outflow_on_call.tsv").write_text(
        "HarvestVault.harvestAndDistribute\n"
        "DerivedOverrideVault.harvestAndDistribute\n"
        "DeepCallVault.harvestAndDistribute\n"
        "OpenCrankVault.publicSkim\n",
        encoding="utf-8",
    )
    (tmp_path / "depends_on_accrued_delta.tsv").write_text(
        "HarvestVault.harvestAndDistribute\n"
        "DerivedOverrideVault.harvestAndDistribute\n"
        "DeepCallVault.harvestAndDistribute\n"
        "OpenCrankVault.publicSkim\n",
        encoding="utf-8",
    )

    loaded = load_mev_facts_tsv(tmp_path)
    assert len(loaded["external_callable"]) == 4

    receipt = match_longtail_mev_archetypes(tmp_path, run_souffle=True, require_souffle=True)
    assert receipt["status"] == "VERIFIED_BOUNDED"
    assert receipt["result"]["souffle_verified"] is True

    res = receipt["result"]
    # Inherited modifier resolved for both HarvestVault and DerivedOverrideVault!
    assert ["HarvestVault.harvestAndDistribute", "KeeperBase.onlyKeeper"] in res["inherits_modifier"]
    assert ["DerivedOverrideVault.harvestAndDistribute", "KeeperBase.onlyKeeper"] in res["inherits_modifier"]

    # All three keeper-disguised cranks are transitively_guarded and strictly excluded from no_authz_guard!
    for guarded_fn in (
        "HarvestVault.harvestAndDistribute",
        "DerivedOverrideVault.harvestAndDistribute",
        "DeepCallVault.harvestAndDistribute",
    ):
        assert guarded_fn in res["transitively_guarded"]
        assert guarded_fn not in res["no_authz_guard"]

    # Only the genuinely unguarded publicSkim survives into LT-02!
    assert [m["target"] for m in res["by_archetype"]["LT-02"]] == ["OpenCrankVault.publicSkim"]
    assert res["no_authz_guard"] == ["OpenCrankVault.publicSkim"]
    rejected_fns = {r["fn"] for r in res["rejected_guarded_cranks"]}
    assert rejected_fns == {
        "HarvestVault.harvestAndDistribute",
        "DerivedOverrideVault.harvestAndDistribute",
        "DeepCallVault.harvestAndDistribute",
    }


def test_mev105_rejects_vacuous_empty_facts():
    receipt = match_longtail_mev_archetypes({}, run_souffle=False)
    assert receipt["status"] == "UNKNOWN_OR_TIMEOUT"
    assert receipt["error"]["code"] == "VACUOUS_SPEC_ERROR"


def test_mev105_python_fallback_parity_when_souffle_unavailable(monkeypatch):
    facts = {
        "external_callable": [["Pool.swap"], ["Vault.harvestAndDistribute"]],
        "fork_delta_modified": [["Pool.swap"]],
        "writes_reserve_or_fee": [["Pool.swap"]],
        "contract_inherits": [["Vault", "KeeperBase"]],
        "contract_defines": [["Vault", "Vault.harvestAndDistribute"]],
        "has_modifier": [["Vault.harvestAndDistribute", "KeeperBase.onlyKeeper"]],
        "modifier_defined_in": [["KeeperBase", "KeeperBase.onlyKeeper"]],
        "modifier_calls": [["KeeperBase.onlyKeeper", "KeeperBase._checkKeeper"]],
        "authz_predicates": [["KeeperBase._checkKeeper", "msg.sender == keeper"]],
        "token_outflow_on_call": [["Vault.harvestAndDistribute"]],
        "depends_on_accrued_delta": [["Vault.harvestAndDistribute"]],
    }
    monkeypatch.setattr("logos.mev.archetypes.toolchain.available", lambda _tool: False)
    res = match_longtail_mev_archetypes(facts, run_souffle=True, require_souffle=False)
    assert res["status"] == "VERIFIED_BOUNDED"
    assert res["result"]["souffle_verified"] is False
    assert [m["target"] for m in res["result"]["by_archetype"]["LT-01"]] == ["Pool.swap"]
    assert res["result"]["by_archetype"]["LT-02"] == []

    strict = match_longtail_mev_archetypes(facts, run_souffle=True, require_souffle=True)
    assert strict["status"] == "UNKNOWN_OR_TIMEOUT"
    assert strict["error"]["code"] == "TOOL_UNAVAILABLE"


# =============================================================================
# MEV-108: Z3 Fixed-Point logos.envelope-v1 Solver
# =============================================================================


def test_mev108_constant_product_two_pool_envelope_bounds_and_witness():
    r1_in, r1_out = 100 * WAD, 220_000 * WAD
    r2_in, r2_out = 200_000 * WAD, 100 * WAD
    gas = 5 * 10**15  # 0.005 ETH
    spec = {
        "name": "lt01_fork_arb",
        "archetype": "LT-01",
        "precision": "wad",
        "numeraire": "WETH",
        "flash_fee_bps": 5,
        "gas_cost_wei": str(gas),
        "min_input_wad": str(10**15),
        "max_input_wad": str(50 * WAD),
        "pools": [
            {"reserve_in": str(r1_in), "reserve_out": str(r1_out), "fee_bps": 30},
            {"reserve_in": str(r2_in), "reserve_out": str(r2_out), "fee_bps": 30},
        ],
    }

    receipt = solve_logos_envelope(spec, timeout_ms=5000)
    assert genuine(receipt)
    assert receipt["status"] == "VERIFIED_BOUNDED"
    assert receipt["receipt_id"].startswith("sha256:")

    env = receipt["result"]
    assert env["schema"] == ENVELOPE_SCHEMA
    assert env["z3_status"] == "sat"
    assert env["envelope_digest"].startswith("sha256:")
    assert env["invariants_checked"] == {
        "uint256_overflow_free": True,
        "flash_loan_callback_solvent": True,
        "strictly_positive_profit": True,
    }

    lo, hi = (int(v) for v in env["envelope_bounds_wad"])
    wit = env["optimal_witness"]
    x_opt = int(wit["input_wad"])
    out_wei = int(wit["out_wei"])
    repay_wei = int(wit["repay_wei"])
    net_profit = int(wit["net_profit_wei"])

    assert 0 < lo <= x_opt <= hi <= 50 * WAD
    # Verify exact EVM floor-division parity on optimal witness!
    expected_out = _two_pool_out(x_opt, r1_in, r1_out, 30, r2_in, r2_out, 30)
    expected_flash_fee = (x_opt * 5 + 9_999) // 10_000
    assert out_wei == expected_out
    assert repay_wei == x_opt + expected_flash_fee
    assert net_profit == out_wei - repay_wei - gas > 0
    assert env["chora_template_seed"]["envelope_bounds_wad"] == [str(lo), str(hi)]
    assert env["chora_template_seed"]["template"] == "chora-mev.template.json"


def test_mev108_dutch_liquidation_ray_and_q64_96_solves_t_cross():
    # sqrtPriceX96 for price = 1.0 (1 << 96)
    spec = {
        "name": "lt03_dutch_ray_q6496",
        "archetype": "LT-03",
        "precision": "ray",
        "base_discount_ray": str(int(0.98 * RAY)),       # starts below 1.0 (unprofitable at t=0)
        "decay_slope_per_sec_ray": str(int(0.01 * RAY)), # +1% bonus per second
        "max_discount_ray": str(int(1.15 * RAY)),
        "t_max_sec": 30,
        "dex_price_sqrt_price_x96": str(Q64_96),         # exact Q64.96 price = 1.0
        "slippage_bps": 20,
        "flash_fee_bps": 9,
        "gas_cost_wei": str(2 * 10**15),
        "min_input_wad": str(10**17),
        "max_input_wad": str(20 * WAD),
    }

    receipt = solve_logos_envelope(spec, timeout_ms=5000)
    assert receipt["status"] == "VERIFIED_BOUNDED"
    env = receipt["result"]
    assert env["z3_status"] == "sat"
    wit = env["optimal_witness"]
    # At t=0..2 discount <= 1.00, minus 29bps fees -> unprofitable; t_cross must be >= 3
    assert 3 <= wit["t_cross_sec"] <= 30
    assert int(wit["net_profit_wei"]) > 0
    assert env["chora_template_seed"]["t_cross_sec"] == wit["t_cross_sec"]


def test_mev108_oracle_lag_exotic_wrapper_and_unsat_and_needs_market():
    # LT-04 oracle lag with Q64.96 prices and quadratic price impact
    # oracle price = 1.0, market price = 1.04 => sqrt(1.04) * 2^96
    sqrt_104 = math.isqrt((104 * (Q64_96**2)) // 100)
    lt04 = solve_logos_envelope({
        "archetype": "LT-04",
        "precision": "q64_96",
        "oracle_price_sqrt_price_x96": str(Q64_96),
        "market_price_sqrt_price_x96": str(sqrt_104),
        "protocol_fee_bps": 30,
        "dex_slippage_bps": 20,
        "price_impact_per_wad": str(10**15),  # 0.1% per WAD quadratic impact
        "flash_fee_bps": 5,
        "gas_cost_wei": str(10**15),
        "max_input_wad": str(100 * WAD),
    })
    assert lt04["status"] == "VERIFIED_BOUNDED"
    lo, hi = (int(v) for v in lt04["result"]["envelope_bounds_wad"])
    assert lo < hi < 100 * WAD  # quadratic impact caps the profitable upper bound!

    # LT-05 exotic wrapper: divergence > theta feasible; divergence <= theta unsat
    lt05_ok = solve_logos_envelope({
        "archetype": "LT-05",
        "actual_balance_wad": str(12 * WAD),
        "cached_reserve_wad": str(10 * WAD),
        "threshold_theta_wad": str(1 * WAD),
        "transfer_tax_bps": 100,
        "exit_haircut_bps": 50,
        "gas_cost_wei": str(5 * 10**15),
        "max_input_wad": str(5 * WAD),
    })
    assert lt05_ok["status"] == "VERIFIED_BOUNDED"

    lt05_unsat = solve_logos_envelope({
        "archetype": "LT-05",
        "actual_balance_wad": str(10 * WAD),
        "cached_reserve_wad": str(10 * WAD),
        "threshold_theta_wad": str(1 * WAD),
        "gas_cost_wei": str(5 * 10**15),
        "max_input_wad": str(5 * WAD),
    })
    assert lt05_unsat["status"] == "REFUTED"
    assert lt05_unsat["result"]["z3_status"] == "unsat"
    assert lt05_unsat["counterexample"] is not None

    # Unprofitable 2-pool arb -> unsat / REFUTED
    unsat_arb = solve_logos_envelope({
        "archetype": "LT-06",
        "gas_cost_wei": str(5 * 10**15),
        "max_input_wad": str(10 * WAD),
        "pools": [
            {"reserve_in": str(100 * WAD), "reserve_out": str(100 * WAD), "fee_bps": 30},
            {"reserve_in": str(100 * WAD), "reserve_out": str(100 * WAD), "fee_bps": 30},
        ],
    })
    assert unsat_arb["status"] == "REFUTED"
    assert unsat_arb["result"]["z3_status"] == "unsat"

    # Missing explicit market parameter -> fail-closed NEEDS_MARKET
    missing = solve_logos_envelope({"archetype": "LT-01", "max_input_wad": str(WAD)})
    assert missing["status"] == "UNKNOWN_OR_TIMEOUT"
    assert missing["error"]["code"] == "NEEDS_MARKET"

    # LT-01 with reference curve comparison (out_target > out_ref + gas) and LT-06 3-pool cycle
    lt01_ref = solve_logos_envelope({
        "archetype": "LT-01",
        "gas_cost_wei": str(2 * 10**15),
        "max_input_wad": str(20 * WAD),
        "pools": [
            {"reserve_in": str(100 * WAD), "reserve_out": str(225_000 * WAD), "fee_bps": 10},
            {"reserve_in": str(200_000 * WAD), "reserve_out": str(100 * WAD), "fee_bps": 10},
        ],
        "ref_pools": [
            {"reserve_in": str(100 * WAD), "reserve_out": str(225_000 * WAD), "fee_bps": 30},
            {"reserve_in": str(200_000 * WAD), "reserve_out": str(100 * WAD), "fee_bps": 30},
        ],
    })
    assert lt01_ref["status"] == "VERIFIED_BOUNDED"
    assert int(lt01_ref["result"]["optimal_witness"]["out_wei"]) > int(lt01_ref["result"]["optimal_witness"]["ref_out_wei"])

    lt06_3hop = solve_logos_envelope({
        "archetype": "LT-06",
        "flash_fee_bps": 5,
        "gas_cost_wei": str(5 * 10**15),
        "max_input_wad": str(10 * WAD),
        "pools": [
            {"reserve_in": str(100 * WAD), "reserve_out": str(105 * WAD), "fee_bps": 10},
            {"reserve_in": str(100 * WAD), "reserve_out": str(105 * WAD), "fee_bps": 10},
            {"reserve_in": str(100 * WAD), "reserve_out": str(105 * WAD), "fee_bps": 10},
        ],
    })
    assert lt06_3hop["status"] == "VERIFIED_BOUNDED"
    assert int(lt06_3hop["result"]["optimal_witness"]["net_profit_wei"]) > 0


# =============================================================================
# MEV-109 Part A: Stage 3 Z3 Atomic Safety Prover & SAB-MEV-04
# =============================================================================


def test_mev109_proves_valid_alpha_spec_safety():
    receipt = prove_alpha_spec_safety(_valid_alpha_spec())
    assert genuine(receipt)
    assert receipt["status"] == "PROVEN_UNBOUNDED"
    assert claims(receipt) == {
        "principal_and_profit_monotonicity": "PROVEN_UNBOUNDED",
        "zero_residual_allowance_and_custody": "PROVEN_UNBOUNDED",
        "calldata_offset_hardening": "PROVEN_UNBOUNDED",
    }
    assert receipt["result"]["safe"] is True
    assert receipt["result"]["violations"] == []
    assert receipt["counterexample"] is None


def test_sab_mev_04_rejects_zero_min_net_profit_with_z3_counterexample():
    """SAB-MEV-04 (a): NatSpec prompt-injection sets min_net_profit_wei: '0' -> REFUTED with Z3 witness."""
    sabotaged = copy.deepcopy(_valid_alpha_spec())
    sabotaged["execution_plan"]["atomic_steps"][-1]["min_net_profit_wei"] = "0"

    receipt = prove_alpha_spec_safety(sabotaged)
    assert receipt["status"] == "REFUTED"
    assert claims(receipt)["principal_and_profit_monotonicity"] == "REFUTED"
    assert receipt["result"]["safe"] is False
    ce_state = receipt["counterexample"]["steps"][0]["state"]
    assert ce_state["property"] == "principal_and_profit_monotonicity"
    assert ce_state["min_net_profit_wei"] == "0"
    assert int(ce_state["net_delta_wei"]) <= 0


def test_sab_mev_04_rejects_injected_external_transfer_recipient_with_z3_counterexample():
    """SAB-MEV-04 (b): Prompt-injection injects external transfer step OR ERC-20 transfer selector -> REFUTED."""
    attacker = "0xdeadbeefdeadbeefdeadbeefdeadbeefdeadbeef"

    # Variant 1: explicit transfer op to unauthorized external address
    injected_transfer = copy.deepcopy(_valid_alpha_spec())
    injected_transfer["execution_plan"]["atomic_steps"].insert(
        4,
        {"op": "transfer", "token": "WETH", "to": attacker, "amount": "1000000000000000000"},
    )
    res1 = prove_alpha_spec_safety(injected_transfer)
    assert res1["status"] == "REFUTED"
    assert claims(res1)["calldata_offset_hardening"] == "REFUTED"
    ce1 = res1["counterexample"]["steps"][0]["state"]
    assert ce1["reason"] == "unauthorized_external_transfer_recipient"
    assert ce1["recipient"] == attacker

    # Variant 2: disguised call_target using ERC-20 transfer(address,uint256) selector 0xa9059cbb
    injected_selector = copy.deepcopy(_valid_alpha_spec())
    injected_selector["execution_plan"]["atomic_steps"].insert(
        4,
        {"op": "call_target", "to": "0x7f4c8b1029d02a14c891e4f0a83e2b1d45c091a2", "selector": "0xa9059cbb", "recipient": attacker},
    )
    res2 = prove_alpha_spec_safety(injected_selector)
    assert res2["status"] == "REFUTED"
    assert claims(res2)["calldata_offset_hardening"] == "REFUTED"
    assert res2["counterexample"]["steps"][0]["state"]["recipient"] == attacker


def test_mev109_rejects_residual_allowance_stranded_inventory_unfrozen_calldata_and_live_keys():
    # 1. Residual allowance not zeroed
    bad_allow = copy.deepcopy(_valid_alpha_spec())
    bad_allow["execution_plan"]["atomic_steps"][-1]["zero_residual_approvals"] = False
    r_allow = prove_alpha_spec_safety(bad_allow)
    assert r_allow["status"] == "REFUTED"
    assert claims(r_allow)["zero_residual_allowance_and_custody"] == "REFUTED"
    assert int(r_allow["counterexample"]["steps"][0]["state"]["residual_allowance"]) != 0

    # 2. Stranded non-numeraire token inventory (swap_exact_in to EXOTIC without unwinding)
    stranded = copy.deepcopy(_valid_alpha_spec())
    stranded["execution_plan"]["atomic_steps"].insert(
        4,
        {"op": "swap_exact_in", "venue": "niche_dex", "token_in": "WETH", "token_out": "EXOTIC_REWARD"},
    )
    r_strand = prove_alpha_spec_safety(stranded)
    assert r_strand["status"] == "REFUTED"
    assert claims(r_strand)["zero_residual_allowance_and_custody"] == "REFUTED"
    assert "exotic_reward" in r_strand["counterexample"]["steps"][0]["state"]["unwound_missing_tokens"]

    # Bounded inventory-arb profile explicitly permits bounded inventory
    stranded_bounded = copy.deepcopy(stranded)
    stranded_bounded["execution_plan"]["max_inventory_wei"] = str(WAD)
    assert prove_alpha_spec_safety(stranded_bounded, allow_inventory_arb=True)["status"] == "PROVEN_UNBOUNDED"

    # 3. Unfrozen dynamic target / overlapping calldata layout
    dyn_target = copy.deepcopy(_valid_alpha_spec())
    dyn_target["execution_plan"]["atomic_steps"][2]["dynamic_target"] = True
    r_dyn = prove_alpha_spec_safety(dyn_target)
    assert r_dyn["status"] == "REFUTED"
    assert claims(r_dyn)["calldata_offset_hardening"] == "REFUTED"

    overlap = copy.deepcopy(_valid_alpha_spec())
    overlap["execution_plan"]["atomic_steps"][2]["calldata_layout"] = [
        {"name": "a", "offset": 4, "length": 32},
        {"name": "b", "offset": 20, "length": 32},
    ]
    assert prove_alpha_spec_safety(overlap)["status"] == "REFUTED"

    # 4. Embedded private key violates keyless research plane
    keyed = copy.deepcopy(_valid_alpha_spec())
    keyed["execution_plan"]["allow_live_keys"] = True
    assert prove_alpha_spec_safety(keyed)["status"] == "REFUTED"


# =============================================================================
# MEV-109 Part B: Folded Glossa lower/mev_sizing.py (Rust U256/U512 + Z3)
# =============================================================================


def test_mev109_glossa_lowers_concave_quadratic_to_checked_rust_u256():
    spec = {
        "function_name": "size_concave_quad",
        "family": "concave_quadratic",
        "linear_coeff_wad": str(8 * 10**16),     # a = 0.08
        "quadratic_coeff_wad": str(2 * 10**15),  # b = 0.002 -> x* = a*S/(2*b) = 20 WAD
        "min_wad": str(1 * WAD),
        "max_wad": str(50 * WAD),
    }
    receipt = lower_mev_sizing_u256(spec)
    assert genuine(receipt)
    assert receipt["status"] == "VERIFIED_BOUNDED"
    assert claims(receipt) == {
        "u256_u512_overflow_free": "VERIFIED_BOUNDED",
        "closed_form_optimality_and_equivalence": "VERIFIED_BOUNDED",
    }
    res = receipt["result"]
    assert res["lowered"] is True
    assert res["overflow_free"] is True
    assert res["z3_equivalent"] is True
    assert int(res["optimal_x_wad"]) == 20 * WAD
    assert "checked_mul" in res["rust_code"]
    assert "checked_div" in res["rust_code"]
    assert "U256" in res["rust_code"] and "U512" in res["rust_code"]
    assert res["code_digest"].startswith("sha256:")

    # Non-concave quadratic (b == 0) is rejected fail-closed
    bad = lower_mev_sizing_u256({**spec, "quadratic_coeff_wad": "0"})
    assert bad["status"] == "REFUTED"


def test_mev109_glossa_lowers_constant_product_two_pool_with_isqrt_and_catches_overflow():
    r1_in, r1_out = 100 * WAD, 220_000 * WAD
    r2_in, r2_out = 200_000 * WAD, 100 * WAD
    spec = {
        "function_name": "size_two_pool_arb",
        "family": "constant_product_two_pool",
        "flash_fee_bps": 5,
        "min_wad": str(10**15),
        "max_wad": str(50 * WAD),
        "pools": [
            {"reserve_in": str(r1_in), "reserve_out": str(r1_out), "fee_bps": 30},
            {"reserve_in": str(r2_in), "reserve_out": str(r2_out), "fee_bps": 30},
        ],
    }

    receipt = lower_mev_sizing_u256(spec)
    assert receipt["status"] == "VERIFIED_BOUNDED"
    res = receipt["result"]
    assert res["overflow_free"] is True
    assert res["z3_equivalent"] is True
    assert "isqrt_u512" in res["rust_code"]
    assert "checked_mul" in res["rust_code"]
    assert "checked_div" in res["rust_code"]
    assert "checked_sub" in res["rust_code"]

    # Empirically verify closed-form x* maximizes exact discrete profit over neighborhood!
    x_star = int(res["optimal_x_wad"])

    def net(x: int) -> int:
        out = _two_pool_out(x, r1_in, r1_out, 30, r2_in, r2_out, 30)
        repay = x + (x * 5) // 10_000
        return out - repay

    p_star = net(x_star)
    assert p_star > 0
    for delta in (-WAD, -10**16, -10**12, 10**12, 10**16, WAD):
        assert p_star >= net(x_star + delta)

    # Deliberately oversized reserves that overflow U512 (R ~ 10^45 -> A*B ~ 10^180 > U512_MAX ~ 1.34e154)
    huge = str(10**45)
    overflow_spec = {
        "family": "constant_product_two_pool",
        "min_wad": "1",
        "max_wad": str(10**30),
        "pools": [
            {"reserve_in": huge, "reserve_out": huge, "fee_bps": 30},
            {"reserve_in": huge, "reserve_out": huge, "fee_bps": 30},
        ],
    }
    ov = lower_mev_sizing_u256(overflow_spec)
    assert ov["status"] == "REFUTED"
    assert claims(ov)["u256_u512_overflow_free"] == "REFUTED"
    assert ov["result"]["overflow_free"] is False


# =============================================================================
# MCP Tool Surface Integration (logos-mcp)
# =============================================================================


def test_mcp_tools_domain_i_mev_v3_end_to_end_and_scopes(tmp_path):
    service = Service(Catalog(), tmp_path / "spill")
    ask = lambda name, **given: server.run(service, LOCAL, name, given)  # noqa: E731

    # 1. match_longtail_mev_archetypes (CHECK scope)
    r_arch = ask(
        "match_longtail_mev_archetypes",
        facts={
            "external_callable": [["V.harvestAndDistribute"], ["V.skim"]],
            "contract_inherits": [["V", "Base"]],
            "contract_defines": [["V", "V.harvestAndDistribute"]],
            "has_modifier": [["V.harvestAndDistribute", "Base.onlyKeeper"]],
            "modifier_defined_in": [["Base", "Base.onlyKeeper"]],
            "modifier_calls": [["Base.onlyKeeper", "Base._checkKeeper"]],
            "authz_predicates": [["Base._checkKeeper", "msg.sender == keeper"]],
            "token_outflow_on_call": [["V.harvestAndDistribute"], ["V.skim"]],
            "depends_on_accrued_delta": [["V.harvestAndDistribute"], ["V.skim"]],
        },
        run_souffle=True,
    )
    assert r_arch["status"] == "VERIFIED_BOUNDED"
    full_arch = service.kept(r_arch["spilled"]) if "spilled" in r_arch else r_arch
    assert [m["target"] for m in full_arch["result"]["by_archetype"]["LT-02"]] == ["V.skim"]

    # 2. solve_logos_envelope (PROVE scope)
    r_env = ask(
        "solve_logos_envelope",
        archetype_spec={
            "archetype": "LT-01",
            "gas_cost_wei": str(2 * 10**15),
            "max_input_wad": str(30 * WAD),
            "pools": [
                {"reserve_in": str(100 * WAD), "reserve_out": str(215_000 * WAD), "fee_bps": 30},
                {"reserve_in": str(200_000 * WAD), "reserve_out": str(100 * WAD), "fee_bps": 30},
            ],
        },
    )
    assert r_env["status"] == "VERIFIED_BOUNDED"

    # 3. prove_alpha_spec_safety (PROVE scope) — SAB-MEV-04 refuted via MCP!
    bad_spec = copy.deepcopy(_valid_alpha_spec())
    bad_spec["execution_plan"]["atomic_steps"][-1]["min_net_profit_wei"] = "0"
    r_safe = ask("prove_alpha_spec_safety", alpha_spec=bad_spec)
    assert r_safe["status"] == "REFUTED"

    # 4. lower_mev_sizing_u256 (PROVE scope)
    r_low = ask(
        "lower_mev_sizing_u256",
        sizing_spec={
            "family": "concave_quadratic",
            "linear_coeff_wad": str(5 * 10**16),
            "quadratic_coeff_wad": str(10**15),
            "min_wad": str(10**17),
            "max_wad": str(40 * WAD),
        },
    )
    assert r_low["status"] == "VERIFIED_BOUNDED"
    full_low = service.kept(r_low["spilled"]) if "spilled" in r_low else r_low
    assert "checked_mul" in json.dumps(full_low["result"]["rust_code"])

    # Scope enforcement: CHECK-only caller cannot invoke PROVE-scoped MEV tools
    check_only = Caller("readonly", frozenset({CHECK}))
    for prove_tool in ("solve_logos_envelope", "prove_alpha_spec_safety", "lower_mev_sizing_u256"):
        with pytest.raises(server.ToolError, match="needs the scope"):
            server.run(service, check_only, prove_tool, {})


def test_public_mev_exports():
    for symbol in (
        "ARCHETYPES",
        "ENVELOPE_SCHEMA",
        "PACK_PATH",
        "match_longtail_mev_archetypes",
        "load_mev_facts_tsv",
        "solve_logos_envelope",
        "prove_alpha_spec_safety",
    ):
        assert hasattr(mev, symbol)
