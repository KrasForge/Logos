"""Verification suite for ADR-0017 (CHORA-230 Soufflé firewall & LOGOS-218 co-verification).

Covers:
- CHORA-230: Stratified Soufflé 2.5 ``arch_chora.dl`` pure-core header & FP compiler-flag firewall
  with 100% live Soufflé / Python Datalog parity and sabotage gates (``<fstream>``, ``-ffast-math``,
  all 12 forbidden headers, all 5 forbidden flags, transitive local includes, core->shell breaches).
- LOGOS-218 (1): Pre-proof Chora ``boundary_hunt`` fast falsification (< 100 ms) short-circuiting
  heavy Apalache/TLC/Z3 runs (``heavy_solver_skipped == True``) with deterministic ``chora.witness-v1``.
- LOGOS-218 (2): Stability-frontier clamp synthesis (``lease_timeout_ms >= 3 * max_gc_pause_ms``,
  affine clamps, interval clamps) discharged universally in live Z3 5.5.0 (``PROVEN_UNBOUNDED``).
- LOGOS-218 (3): Folded Glossa ``logos emit --target chora`` + ``emit_rust_guards`` with 100%
  transition-level agreement verified against compiled ``rustc`` binary and Chora string evaluator.
- MCP tool registration & scope enforcement on ``logos-mcp``.
"""

from __future__ import annotations

import itertools
import json
import shutil
import subprocess
from pathlib import Path
from typing import Any

import pytest
from conftest import claims, fixture

from logos import cli
from logos.catalog import Catalog
from logos.chora_bridge import (
    CHORA_MODEL_SCHEMA,
    CHORA_RECEIPT_SCHEMA,
    CHORA_WITNESS_SCHEMA,
    FORBIDDEN_FLAGS,
    FORBIDDEN_HEADERS,
    GLOSSA_RUST_SCHEMA,
    check_chora_arch_firewall,
    emit_chora_model_v1,
    emit_rust_guards,
    eval_chora_expr,
    eval_chora_transition,
    preflight_falsify_with_chora,
    synthesize_and_prove_clamps,
)
from logos.mcp import server
from logos.mcp.access import CHECK, LOCAL, Caller
from logos.mcp.tools import Service
from logos.receipt import genuine

# =============================================================================
# Helpers
# =============================================================================


def _lease_gc_model(*, multiplier: int = 3, offset: int = 0) -> dict[str, Any]:
    """Bounded timing model: multi-phase lease protocol experiencing GC pauses.

    Without a clamp (e.g., ``lease_timeout_ms >= 3 * max_gc_pause_ms``), a GC storm
    violates ``elapsed_ms <= lease_timeout_ms`` and triggers split-brain.
    Wide integer bounds [10, 5000] x [1, 1000] make naive exhaustive BFS huge (5M+ pairs),
    while Chora ``boundary_hunt`` falsifies it in milliseconds.
    """
    if offset == 0:
        stall_expr: dict[str, Any] = {"op": "*", "args": [multiplier, {"var": "max_gc_pause_ms"}]}
    else:
        stall_expr = {
            "op": "+",
            "args": [{"op": "*", "args": [multiplier, {"var": "max_gc_pause_ms"}]}, offset],
        }
    return {
        "contract": "logos.model-v1",
        "name": f"lease_gc_protocol_{multiplier}x_{offset}",
        "variables": {
            "lease_timeout_ms": {"type": "int", "min": 10, "max": 5000},
            "max_gc_pause_ms": {"type": "int", "min": 1, "max": 1000},
            "phase": {"type": "enum", "values": ["idle", "acquired", "stalled"]},
            "elapsed_ms": {"type": "int", "min": 0, "max": 10000},
        },
        "init": {
            "op": "and",
            "args": [
                {"op": "==", "args": [{"var": "phase"}, "idle"]},
                {"op": "==", "args": [{"var": "elapsed_ms"}, 0]},
            ],
        },
        "actions": [
            {
                "name": "acquire_lease",
                "guard": {"op": "==", "args": [{"var": "phase"}, "idle"]},
                "effect": {"phase": "acquired", "elapsed_ms": 0},
            },
            {
                "name": "gc_pause_burst",
                "guard": {"op": "==", "args": [{"var": "phase"}, "acquired"]},
                "effect": {
                    "phase": "stalled",
                    "elapsed_ms": stall_expr,
                },
            },
            {
                "name": "renew_lease",
                "guard": {
                    "op": "and",
                    "args": [
                        {"op": "==", "args": [{"var": "phase"}, "stalled"]},
                        {"op": "<=", "args": [{"var": "elapsed_ms"}, {"var": "lease_timeout_ms"}]},
                    ],
                },
                "effect": {"phase": "idle", "elapsed_ms": 0},
            },
        ],
        "properties": [
            {
                "name": "inv_no_lease_expiry_during_gc",
                "kind": "invariant",
                "expr": {"op": "<=", "args": [{"var": "elapsed_ms"}, {"var": "lease_timeout_ms"}]},
            }
        ],
    }


def _write_clean_chora_tree(root: Path) -> None:
    (root / "src" / "core").mkdir(parents=True, exist_ok=True)
    (root / "src" / "shell").mkdir(parents=True, exist_ok=True)
    (root / "src" / "core" / "vm.hpp").write_text(
        "#pragma once\n"
        "#include <cstdint>\n"
        "#include <array>\n"
        "// #include <fstream>  // commented out, must not trigger\n"
        "/*\n"
        " * #include <iostream>\n"
        " */\n"
        "struct VmState { std::uint64_t pc; };\n",
        encoding="utf-8",
    )
    (root / "src" / "core" / "vm.cpp").write_text(
        '#include "vm.hpp"\n'
        "#include <cmath>\n"
        "#include <vector>\n"
        "#include <algorithm>\n"
        "double eval_step(double x) { return std::fma(x, 1.0, 0.0); }\n",
        encoding="utf-8",
    )
    # src/shell/ IS allowed to use I/O, network, wall-clock, and threading headers
    (root / "src" / "shell" / "mcp_server.cpp").write_text(
        "#include <fstream>\n"
        "#include <iostream>\n"
        "#include <chrono>\n"
        "#include <sys/socket.h>\n"
        "#include <thread>\n"
        "#include <mutex>\n"
        "int main() { return 0; }\n",
        encoding="utf-8",
    )
    (root / "CMakeLists.txt").write_text(
        "cmake_minimum_required(VERSION 3.20)\n"
        "project(chora LANGUAGES CXX)\n"
        "add_library(chora_core STATIC src/core/vm.cpp)\n"
        "target_compile_options(chora_core PRIVATE -O2 -ffp-contract=off -fno-fast-math)\n"
        "add_executable(chora_shell src/shell/mcp_server.cpp)\n"
        "target_compile_options(chora_shell PRIVATE -O2)\n",
        encoding="utf-8",
    )


# =============================================================================
# CHORA-230: Pure-Core Header & Compiler-Flag Firewall (Live Soufflé 2.5 Parity)
# =============================================================================


@pytest.mark.tool("souffle")
def test_chora_230_clean_synthetic_tree_passes_with_live_souffle_parity(tmp_path: Path):
    """Clean C++17 src/core/ with pure math headers and strict FP flags passes with live Soufflé 2.5 parity."""
    repo = tmp_path / "chora_clean"
    facts_dir = tmp_path / "tsv_facts"
    _write_clean_chora_tree(repo)

    receipt = check_chora_arch_firewall(
        repo,
        run_souffle=True,
        require_souffle=True,
        facts_out_dir=facts_dir,
    )
    assert genuine(receipt)
    assert receipt["status"] == "VERIFIED_BOUNDED"
    assert claims(receipt)["souffle_parity"] == "VERIFIED_BOUNDED"
    assert claims(receipt)["chora_inv_02_pure_core_headers"] == "VERIFIED_BOUNDED"
    assert claims(receipt)["chora_inv_02_deterministic_fp_flags"] == "VERIFIED_BOUNDED"

    res = receipt["result"]
    assert res["verdict"] == "PASS"
    assert res["clean"] is True
    assert res["souffle_verified"] is True
    assert res["python_souffle_parity"] is True
    assert res["violations"] == []
    assert set(res["clean_core_units"]) == {"src/core/vm.cpp", "src/core/vm.hpp"}
    # TSV facts emitted cleanly
    assert (facts_dir / "core_unit.facts").is_file()
    assert (facts_dir / "unit_include.facts").is_file()
    assert (facts_dir / "core_compile_flag.facts").is_file()


@pytest.mark.tool("souffle")
def test_chora_230_sabotage_fstream_and_all_forbidden_headers_souffle_parity(tmp_path: Path):
    """Sabotage gate: injecting #include <fstream> (and all 12 forbidden headers) into src/core/
    fails deterministically with exact (file, line, header) tuples and 100% Soufflé/Python parity."""
    repo = tmp_path / "chora_sab_headers"
    _write_clean_chora_tree(repo)

    # Inject every single forbidden header at known 1-based line numbers
    header_lines = ["// synthetic header sabotage file"]
    expected_tuples: set[tuple[str, int, str]] = set()
    for idx, (hdr, _) in enumerate(FORBIDDEN_HEADERS, start=2):
        header_lines.append(f"#include {hdr}")
        expected_tuples.add(("src/core/sabotage_headers.cpp", idx, hdr))
    # Also test quoted-include evasion attempt (#include "fstream")
    evasion_line = len(header_lines) + 1
    header_lines.append('#include "fstream"')
    expected_tuples.add(("src/core/sabotage_headers.cpp", evasion_line, "<fstream>"))
    (repo / "src" / "core" / "sabotage_headers.cpp").write_text("\n".join(header_lines) + "\n", encoding="utf-8")

    r_souffle = check_chora_arch_firewall(repo, run_souffle=True, require_souffle=True)
    r_python = check_chora_arch_firewall(repo, run_souffle=False)

    assert genuine(r_souffle) and genuine(r_python)
    assert r_souffle["status"] == "REFUTED"
    assert r_python["status"] == "REFUTED"
    assert claims(r_souffle)["souffle_parity"] == "VERIFIED_BOUNDED"
    assert claims(r_souffle)["chora_inv_02_pure_core_headers"] == "REFUTED"
    assert r_souffle["result"]["verdict"] == "REFUTED"
    assert r_souffle["result"]["souffle_verified"] is True
    assert r_souffle["result"]["python_souffle_parity"] is True

    # Live Soufflé and Python evaluator agree 100% on every derived relation
    assert r_souffle["result"]["derived"] == r_python["result"]["derived"]

    found_tuples = {
        (v["file"], v["line"], v["header"])
        for v in r_souffle["result"]["header_violations"]
    }
    assert found_tuples == expected_tuples
    assert r_souffle["counterexample"] is not None


@pytest.mark.tool("souffle")
def test_chora_230_sabotage_ffast_math_all_flags_transitive_and_shell_boundary(tmp_path: Path):
    """Sabotage gate: injecting -ffast-math (and all 5 forbidden flags), transitive forbidden headers,
    and core->shell include breaches fails CI deterministically with 100% Soufflé/Python parity."""
    repo = tmp_path / "chora_sab_flags"
    _write_clean_chora_tree(repo)

    # Inject all 5 forbidden flags across root CMakeLists.txt (multi-line & CMAKE_CXX_FLAGS)
    (repo / "CMakeLists.txt").write_text(
        "cmake_minimum_required(VERSION 3.20)\n"
        "project(chora LANGUAGES CXX)\n"
        "add_library(chora_core STATIC src/core/vm.cpp)\n"
        "target_compile_options(chora_core PRIVATE\n"
        "  -ffast-math\n"
        "  -Ofast\n"
        "  -funsafe-math-optimizations\n"
        ")\n"
        'set(CMAKE_CXX_FLAGS "${CMAKE_CXX_FLAGS} -ffp-contract=fast -ffp-contract=on")\n',
        encoding="utf-8",
    )

    # Inject transitive forbidden header via local include + shell boundary breach
    (repo / "src" / "core" / "sneaky_helper.hpp").write_text(
        "#pragma once\n"
        "#include <fstream>\n",
        encoding="utf-8",
    )
    (repo / "src" / "core" / "kernel.cpp").write_text(
        '#include "sneaky_helper.hpp"\n'
        '#include "../shell/mcp_server.hpp"\n',
        encoding="utf-8",
    )

    r_souffle = check_chora_arch_firewall(repo, run_souffle=True, require_souffle=True)
    r_python = check_chora_arch_firewall(repo, run_souffle=False)

    assert r_souffle["status"] == "REFUTED"
    assert r_python["status"] == "REFUTED"
    assert claims(r_souffle)["souffle_parity"] == "VERIFIED_BOUNDED"
    assert claims(r_souffle)["chora_inv_02_pure_core_headers"] == "REFUTED"
    assert claims(r_souffle)["chora_inv_02_deterministic_fp_flags"] == "REFUTED"
    assert r_souffle["result"]["derived"] == r_python["result"]["derived"]

    flag_tuples = {(v["file"], v["line"], v["flag"]) for v in r_souffle["result"]["flag_violations"]}
    assert flag_tuples == {
        ("CMakeLists.txt", 5, "-ffast-math"),
        ("CMakeLists.txt", 6, "-Ofast"),
        ("CMakeLists.txt", 7, "-funsafe-math-optimizations"),
        ("CMakeLists.txt", 9, "-ffp-contract=fast"),
        ("CMakeLists.txt", 9, "-ffp-contract=on"),
    }
    assert {flag for _, _, flag in flag_tuples} == {f for f, _ in FORBIDDEN_FLAGS}

    # Direct violation on sneaky_helper.hpp:2, transitive violation on kernel.cpp:1, shell breach on kernel.cpp:2
    assert any(
        v["file"] == "src/core/sneaky_helper.hpp" and v["line"] == 2 and v["header"] == "<fstream>"
        for v in r_souffle["result"]["header_violations"]
    )
    assert any(
        v["file"] == "src/core/kernel.cpp" and v["line"] == 1 and v["header"] == "<fstream>"
        for v in r_souffle["result"]["transitive_header_violations"]
    )
    assert any(
        v["file"] == "src/core/kernel.cpp" and v["line"] == 2 and v["target_file"] == "src/shell/mcp_server.hpp"
        for v in r_souffle["result"]["shell_boundary_violations"]
    )


def test_chora_230_vacuous_directory_rejected(tmp_path: Path):
    empty = tmp_path / "empty_repo"
    empty.mkdir()
    receipt = check_chora_arch_firewall(empty, run_souffle=False)
    assert receipt["status"] == "UNKNOWN_OR_TIMEOUT"
    assert receipt["error"]["code"] == "VACUOUS_SPEC_ERROR"


# =============================================================================
# LOGOS-218 (1): Pre-Proof Chora boundary_hunt Fast Falsification (< 100 ms)
# =============================================================================


def test_logos_218_preflight_boundary_hunt_falsifies_under_100ms_and_skips_heavy_solver():
    """Broken bounded timing model is falsified by Chora boundary_hunt in < 100 ms before
    Apalache/TLC/Z3 launches (heavy_solver_skipped == True) with deterministic chora.witness-v1."""
    model = _lease_gc_model(multiplier=3)
    heavy_called = False

    def forbidden_heavy_solver(_m: Any) -> dict[str, Any]:
        nonlocal heavy_called
        heavy_called = True
        raise AssertionError("Heavy Apalache/TLC/Z3 solver MUST be short-circuited on Chora witness!")

    r1 = preflight_falsify_with_chora(model, master_seed=20261225, heavy_solver_callback=forbidden_heavy_solver)
    r2 = preflight_falsify_with_chora(model, master_seed=20261225, heavy_solver_callback=forbidden_heavy_solver)

    assert genuine(r1) and genuine(r2)
    assert heavy_called is False
    assert r1["status"] == "REFUTED"
    assert r1["counterexample"] is not None

    res = r1["result"]
    assert res["verdict"] == "REFUTED"
    assert res["heavy_solver_skipped"] is True
    assert res["elapsed_ms"] < 100.0

    witness = res["chora_witness"]
    assert witness["schema"] == CHORA_WITNESS_SCHEMA
    assert witness["violated_invariant"] == "inv_no_lease_expiry_during_gc"
    assert witness["invariant_margin"] < 0
    assert len(witness["ordered_events"]) >= 2
    assert res["chora_receipt"]["schema"] == CHORA_RECEIPT_SCHEMA
    assert res["chora_receipt"]["status"] == "invariant_violated"

    # Bit-identical determinism across repeated runs with identical master_seed
    assert witness["witness_sha256"] == r2["result"]["chora_witness"]["witness_sha256"]
    assert res["chora_receipt"]["output_sha256"] == r2["result"]["chora_receipt"]["output_sha256"]


def test_logos_218_preflight_clean_model_passes_to_heavy_solver():
    turnstile = fixture("model_turnstile.json")
    called = False

    def heavy_cb(m: Any) -> dict[str, Any]:
        nonlocal called
        called = True
        return {"status": "VERIFIED_BOUNDED", "heavy": True, "name": m["name"]}

    out = preflight_falsify_with_chora(turnstile, heavy_solver_callback=heavy_cb)
    assert called is True
    assert out["heavy"] is True

    standalone = preflight_falsify_with_chora(turnstile)
    assert genuine(standalone)
    assert standalone["status"] == "VERIFIED_BOUNDED"
    assert standalone["result"]["heavy_solver_skipped"] is False
    assert standalone["result"]["needs_symbolic_proof"] is True
    assert standalone["result"]["chora_receipt"]["status"] == "verified_envelope"


# =============================================================================
# LOGOS-218 (2): Clamp-Bound Synthesis -> Live Z3 5.5.0 Universal Discharge
# =============================================================================


def test_logos_218_synthesize_lease_gc_clamp_and_prove_universally_in_z3():
    """Chora sweeps & bisects the stability frontier to propose ``lease_timeout_ms >= 3 * max_gc_pause_ms``,
    then live Z3 5.5.0 universally proves the invariant (PROVEN_UNBOUNDED / PROVED)."""
    model = _lease_gc_model(multiplier=3)

    # Unclamped model is broken
    assert preflight_falsify_with_chora(model)["status"] == "REFUTED"

    # Synthesize clamp + discharge universally in Z3
    receipt = synthesize_and_prove_clamps(model)
    assert genuine(receipt)
    assert receipt["status"] == "PROVEN_UNBOUNDED"
    assert receipt["bounds"] is None
    assert claims(receipt)["chora_frontier_clamp_synthesis"] == "PROVEN_UNBOUNDED"
    assert claims(receipt)["z3_universal_discharge"] == "PROVEN_UNBOUNDED"

    res = receipt["result"]
    assert res["verdict"] == "PROVED"
    assert res["z3_status"] == "PROVED"
    assert res["z3_version"].startswith("5.5")
    assert res["unbounded_parameters_proved"] is True
    assert "lease_timeout_ms >= 3 * max_gc_pause_ms" in res["clamp_exprs"]

    # Feeding the clamped model back into Chora preflight finds zero violations
    clamped = res["clamped_logos_model"]
    recheck = preflight_falsify_with_chora(clamped)
    assert recheck["status"] == "VERIFIED_BOUNDED"
    assert recheck["result"]["chora_witness"] is None


def test_logos_218_synthesize_affine_offset_and_single_interval_clamps_in_z3():
    """Supports both affine clamps (lease_timeout_ms >= 2 * max_gc_pause_ms + 50)
    and single-parameter interval clamps (retry_limit <= 4)."""
    # 1. Affine offset clamp
    affine_model = _lease_gc_model(multiplier=2, offset=50)
    r_aff = synthesize_and_prove_clamps(affine_model)
    assert genuine(r_aff)
    assert r_aff["status"] == "PROVEN_UNBOUNDED"
    assert r_aff["result"]["verdict"] == "PROVED"
    assert "lease_timeout_ms >= 2 * max_gc_pause_ms + 50" in r_aff["result"]["clamp_exprs"]

    # 2. Single-parameter interval clamp (retry_limit <= 4)
    retry_model = {
        "contract": "logos.model-v1",
        "name": "retry_budget_interval",
        "variables": {
            "retry_limit": {"type": "int", "min": 1, "max": 20},
            "attempts": {"type": "int", "min": 0, "max": 20},
        },
        "init": {"op": "==", "args": [{"var": "attempts"}, 0]},
        "actions": [
            {
                "name": "retry_once",
                "guard": {"op": "<", "args": [{"var": "attempts"}, {"var": "retry_limit"}]},
                "effect": {"attempts": {"op": "+", "args": [{"var": "attempts"}, 1]}},
            }
        ],
        "properties": [
            {
                "name": "inv_max_four_retries",
                "kind": "invariant",
                "expr": {"op": "<=", "args": [{"var": "attempts"}, 4]},
            }
        ],
    }
    r_int = synthesize_and_prove_clamps(retry_model)
    assert genuine(r_int)
    assert r_int["status"] == "PROVEN_UNBOUNDED"
    assert r_int["result"]["verdict"] == "PROVED"
    assert "retry_limit <= 4" in r_int["result"]["clamp_exprs"]


def test_logos_218_unprovable_model_refuted_never_vacuous():
    """A model whose invariant is unconditionally false cannot be 'proved' via a vacuous clamp."""
    bad_model = {
        "contract": "logos.model-v1",
        "name": "always_broken_model",
        "variables": {
            "param_x": {"type": "int", "min": 1, "max": 100},
            "flag": {"type": "bool"},
        },
        "init": {"op": "==", "args": [{"var": "flag"}, False]},
        "actions": [
            {
                "name": "break_always",
                "guard": True,
                "effect": {"flag": True},
            }
        ],
        "properties": [
            {
                "name": "inv_never_true",
                "kind": "invariant",
                "expr": {"op": "not", "args": [{"var": "flag"}]},
            }
        ],
    }
    r = synthesize_and_prove_clamps(bad_model)
    assert genuine(r)
    assert r["status"] == "REFUTED"
    assert r["result"]["verdict"] == "REFUTED"
    assert r["counterexample"] is not None


# =============================================================================
# LOGOS-218 (3): Folded Glossa logos emit --target chora & Rust 100% Parity
# =============================================================================


def _rich_protocol_model() -> dict[str, Any]:
    return {
        "contract": "logos.model-v1",
        "name": "escrow_guard_protocol",
        "variables": {
            "phase": {"type": "enum", "values": ["locked", "armed", "settled"]},
            "credits": {"type": "int", "min": 0, "max": 4},
            "limit": {"type": "int", "min": 1, "max": 3},
            "paused": {"type": "bool"},
        },
        "init": {
            "op": "and",
            "args": [
                {"op": "==", "args": [{"var": "phase"}, "locked"]},
                {"op": "==", "args": [{"var": "credits"}, 0]},
                {"op": "==", "args": [{"var": "paused"}, False]},
            ],
        },
        "actions": [
            {
                "name": "deposit",
                "guard": {
                    "op": "and",
                    "args": [
                        {"op": "not", "args": [{"var": "paused"}]},
                        {"op": "==", "args": [{"var": "phase"}, "locked"]},
                        {"op": "<", "args": [{"var": "credits"}, {"var": "limit"}]},
                    ],
                },
                "effect": {
                    "credits": {"op": "+", "args": [{"var": "credits"}, 1]},
                },
            },
            {
                "name": "arm",
                "guard": {
                    "op": "and",
                    "args": [
                        {"op": "==", "args": [{"var": "phase"}, "locked"]},
                        {"op": ">=", "args": [{"var": "credits"}, {"var": "limit"}]},
                    ],
                },
                "effect": {
                    "phase": "armed",
                },
            },
            {
                "name": "settle_or_reset",
                "guard": {"op": "==", "args": [{"var": "phase"}, "armed"]},
                "effect": {
                    "phase": {"op": "ite", "args": [{"var": "paused"}, "locked", "settled"]},
                    "credits": {"op": "ite", "args": [{"var": "paused"}, {"var": "credits"}, 0]},
                },
            },
            {
                "name": "toggle_pause",
                "guard": {"op": "!=", "args": [{"var": "phase"}, "settled"]},
                "effect": {"paused": {"op": "not", "args": [{"var": "paused"}]}},
            },
        ],
        "properties": [
            {
                "name": "inv_settled_zero_credits",
                "kind": "invariant",
                "expr": {
                    "op": "=>",
                    "args": [
                        {"op": "==", "args": [{"var": "phase"}, "settled"]},
                        {"op": "==", "args": [{"var": "credits"}, 0]},
                    ],
                },
            },
            {
                "name": "inv_credits_bounded",
                "kind": "invariant",
                "expr": {"op": "<=", "args": [{"var": "credits"}, 4]},
            },
        ],
    }


def test_logos_218_glossa_emit_chora_and_rust_guards_100_percent_transition_parity(tmp_path: Path):
    """Folded Glossa emitted Rust guards and chora.model-v1 transition guards agree on 100%
    of evaluated state transitions (compiled & executed with real rustc!)."""
    model = _rich_protocol_model()
    chora_model = emit_chora_model_v1(model)
    rust_bundle = emit_rust_guards(model)

    assert chora_model["schema"] == CHORA_MODEL_SCHEMA
    assert chora_model["model_sha256"].startswith("sha256:")
    assert rust_bundle["schema"] == GLOSSA_RUST_SCHEMA
    assert rust_bundle["source_logos_model_sha256"] == chora_model["source_logos_model_sha256"]

    # Enumerate ALL 3 * 5 * 3 * 2 = 90 states across ALL 4 actions = 360 state transitions!
    all_states = [
        {"phase": ph, "credits": cr, "limit": lim, "paused": pa}
        for ph, cr, lim, pa in itertools.product(
            ["locked", "armed", "settled"],
            range(5),
            range(1, 4),
            [False, True],
        )
    ]
    action_names = [a["name"] for a in model["actions"]]

    # Evaluate every state & transition through the emitted chora.model-v1 string expressions
    chora_results: list[tuple[str, bool, str, bool]] = []
    for st in all_states:
        inv_ok = all(bool(eval_chora_expr(inv["expr"], st)) for inv in chora_model["invariants"])
        for act in action_names:
            enabled, nxt = eval_chora_transition(chora_model, act, st)
            nxt_key = (
                f"{nxt['phase']},{nxt['credits']},{nxt['limit']},{str(nxt['paused']).lower()}"
                if nxt is not None
                else "NONE"
            )
            chora_results.append((act, enabled, nxt_key, inv_ok))

    assert len(chora_results) == 90 * 4

    # Compile and execute the emitted Rust guards with real rustc and verify 100% agreement!
    rustc_bin = shutil.which("rustc")
    assert rustc_bin is not None, "rustc is expected for Rust <-> Chora guard parity verification"

    harness = (
        rust_bundle["rust_code"]
        + "\nfn main() {\n"
        + '    let phases = [PhaseEnum::Locked, PhaseEnum::Armed, PhaseEnum::Settled];\n'
        + '    let actions = ["deposit", "arm", "settle_or_reset", "toggle_pause"];\n'
        + "    for &ph in &phases {\n"
        + "        for cr in 0i64..=4i64 {\n"
        + "            for lim in 1i64..=3i64 {\n"
        + "                for &pa in &[false, true] {\n"
        + "                    let st = State { phase: ph, credits: cr, limit: lim, paused: pa };\n"
        + "                    let inv_ok = all_invariants_hold(&st);\n"
        + "                    for &act in &actions {\n"
        + "                        let g = evaluate_guard(act, &st).unwrap();\n"
        + '                        let nxt = match apply_transition(act, &st) {\n'
        + '                            Some(ns) => format!("{},{},{},{}", ns.phase.as_str(), ns.credits, ns.limit, ns.paused),\n'
        + '                            None => "NONE".to_string(),\n'
        + "                        };\n"
        + '                        println!("{}|{}|{}|{}", act, g, nxt, inv_ok);\n'
        + "                    }\n"
        + "                }\n"
        + "            }\n"
        + "        }\n"
        + "    }\n"
        + "}\n"
    )
    rs_file = tmp_path / "parity_harness.rs"
    bin_file = tmp_path / "parity_harness"
    rs_file.write_text(harness, encoding="utf-8")

    comp = subprocess.run([rustc_bin, "--edition", "2021", str(rs_file), "-o", str(bin_file)], capture_output=True, text=True)
    assert comp.returncode == 0, f"rustc failed:\n{comp.stderr}"

    run = subprocess.run([str(bin_file)], capture_output=True, text=True, check=True)
    rust_results: list[tuple[str, bool, str, bool]] = []
    for line in run.stdout.strip().splitlines():
        act, g_str, nxt_key, inv_str = line.split("|")
        rust_results.append((act, g_str == "true", nxt_key, inv_str == "true"))

    assert len(rust_results) == len(chora_results)
    assert rust_results == chora_results


def test_logos_218_cli_emit_target_chora_rust_and_both(tmp_path: Path, capsys: pytest.CaptureFixture[str]):
    """CLI ``logos emit <model.json> --target chora|rust|both`` works cleanly."""
    model_file = tmp_path / "escrow.json"
    model_file.write_text(json.dumps(_rich_protocol_model()), encoding="utf-8")

    # --target chora
    assert cli.main(["emit", str(model_file), "--target", "chora"]) == 0
    chora_out = json.loads(capsys.readouterr().out)
    assert chora_out["schema"] == CHORA_MODEL_SCHEMA
    assert len(chora_out["transitions"]) == 4

    # --target rust
    rust_file = tmp_path / "guards.rs"
    assert cli.main(["emit", str(model_file), "--target", "rust", "--output", str(rust_file)]) == 0
    rust_text = rust_file.read_text(encoding="utf-8")
    assert "pub fn guard_deposit(state: &State) -> bool" in rust_text
    assert "pub fn apply_transition(action: &str, state: &State) -> Option<State>" in rust_text

    # --target both
    assert cli.main(["emit", str(model_file), "--target", "both", "--mode", "boundary_hunt"]) == 0
    both = json.loads(capsys.readouterr().out)
    assert both["chora_model"]["mode"] == "boundary_hunt"
    assert both["rust_guards"]["schema"] == GLOSSA_RUST_SCHEMA


# =============================================================================
# MCP Tool Surface & Scope Enforcement (logos-mcp)
# =============================================================================


@pytest.mark.tool("souffle")
def test_adr0017_mcp_tools_and_scopes(tmp_path: Path):
    service = Service(Catalog(), tmp_path / "spill")
    check_caller = Caller("chora-ci", frozenset({CHECK}))

    # CHECK caller can run check_chora_arch_firewall and emit_chora_model
    sab_tree = tmp_path / "mcp_sab"
    _write_clean_chora_tree(sab_tree)
    (sab_tree / "src" / "core" / "bad.cpp").write_text("#include <fstream>\n", encoding="utf-8")

    fw_res = server.run(
        service,
        check_caller,
        "check_chora_arch_firewall",
        {"repo_path": str(sab_tree), "run_souffle": True, "require_souffle": True},
    )
    assert fw_res["status"] == "REFUTED"

    emit_res = server.run(
        service,
        check_caller,
        "emit_chora_model",
        {"model": fixture("model_turnstile.json"), "include_rust_guards": False},
    )
    assert emit_res["status"] == "VERIFIED_BOUNDED"

    # PROVE tools reject CHECK-only caller
    with pytest.raises(server.ToolError, match="needs the scope"):
        server.run(service, check_caller, "preflight_chora_falsify", {"model": fixture("model_turnstile.json")})

    with pytest.raises(server.ToolError, match="needs the scope"):
        server.run(service, check_caller, "synthesize_chora_clamps", {"model": _lease_gc_model()})

    # LOCAL caller runs preflight falsification and clamp synthesis end-to-end
    pf = server.run(service, LOCAL, "preflight_chora_falsify", {"model": _lease_gc_model()})
    assert pf["status"] == "REFUTED"

    syn = server.run(service, LOCAL, "synthesize_chora_clamps", {"model": _lease_gc_model()})
    assert syn["status"] == "PROVEN_UNBOUNDED"
