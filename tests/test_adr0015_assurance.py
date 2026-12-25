"""Tests for ADR-0015 Logos solver seams (BASANOS-225, 227, 228, 239, 242, 252)."""

from __future__ import annotations

import copy
import random
import struct
import zlib

import pytest
from conftest import claims, fixture

from logos import assurance
from logos.assurance import (
    VACUOUS_SPEC_ERROR,
    check_design_model,
    detect_vacuous_spec,
    discharge_bounded_invariant,
    evaluate_facts_taint,
    load_facts_tsv,
    mitigation_cutset,
    solve_monitor_placement,
    synthesize_guard_witness,
    verify_tenant_rls_queries,
)
from logos.contracts import LogosError
from logos.runners import optimize

TURNSTILE = fixture("model_turnstile.json")


def var(name: str) -> dict:
    return {"var": name}


def op(name: str, *args: object) -> dict:
    return {"op": name, "args": list(args)}


# =============================================================================
# BASANOS-225: Vacuous Spec Check & Multi-Language mitigation_cutset
# =============================================================================


def test_design_model_valid_passes_non_vacuous_check():
    assert detect_vacuous_spec(TURNSTILE) == []
    receipt = check_design_model(TURNSTILE)
    assert receipt["status"] == "VERIFIED_BOUNDED"
    assert receipt["result"]["vacuous"] is False
    assert claims(receipt)["paid"] == "VERIFIED_BOUNDED"


def test_design_model_rejects_unreachable_init_as_vacuous():
    model = copy.deepcopy(TURNSTILE)
    model["init"] = False
    receipt = check_design_model(model)
    assert receipt["status"] == "UNKNOWN_OR_TIMEOUT"
    assert receipt["error"]["code"] == VACUOUS_SPEC_ERROR
    assert receipt["result"]["vacuous"] is True
    assert receipt["result"]["vacuity_reasons"][0]["kind"] == "unreachable_initial"


def test_design_model_rejects_tautological_self_loop_transitions():
    tautological = {
        "contract": "logos.model-v1",
        "name": "tautological_lifecycle",
        "variables": {"phase": {"type": "enum", "values": ["init", "active", "closed"]}},
        "init": op("==", var("phase"), "init"),
        "actions": [
            {"name": "noop_loop", "guard": True, "effect": {"phase": var("phase")}},
        ],
        "properties": [{"name": "never_closed", "kind": "invariant", "expr": op("!=", var("phase"), "closed")}],
    }
    receipt = check_design_model(tautological)
    assert receipt["status"] == "UNKNOWN_OR_TIMEOUT"
    assert receipt["error"]["code"] == VACUOUS_SPEC_ERROR
    kinds = {r["kind"] for r in receipt["result"]["vacuity_reasons"]}
    assert "tautological_transitions" in kinds


def test_design_model_rejects_unreachable_target_and_empty_properties():
    unreachable_terminal = {
        "contract": "logos.model-v1",
        "name": "unreachable_terminal",
        "variables": {"state": {"type": "enum", "values": ["open", "paused", "settled"]}},
        "init": op("==", var("state"), "open"),
        "actions": [
            {"name": "pause", "guard": op("==", var("state"), "open"), "effect": {"state": "paused"}},
            {"name": "resume", "guard": op("==", var("state"), "paused"), "effect": {"state": "open"}},
        ],
        "terminal": op("==", var("state"), "settled"),
        "properties": [{"name": "ok", "kind": "invariant", "expr": op("!=", var("state"), "settled")}],
    }
    receipt = check_design_model(unreachable_terminal)
    assert receipt["status"] == "UNKNOWN_OR_TIMEOUT"
    assert receipt["error"]["code"] == VACUOUS_SPEC_ERROR
    assert any(r["kind"] == "unreachable_target" for r in receipt["result"]["vacuity_reasons"])

    no_props = copy.deepcopy(TURNSTILE)
    no_props["properties"] = []
    receipt_empty = check_design_model(no_props)
    assert receipt_empty["status"] == "UNKNOWN_OR_TIMEOUT"
    assert receipt_empty["error"]["code"] == VACUOUS_SPEC_ERROR
    assert any(r["kind"] == "empty_properties" for r in receipt_empty["result"]["vacuity_reasons"])


def test_mitigation_cutset_multi_language_attack_graph_and_fallback_parity(monkeypatch):
    # Polyglot attack graph across Python API, Rust daemon, Solidity bridge, and Rego policy.
    graph = {
        "name": "polyglot_bridge_attack_graph",
        "entrypoints": ["py_http_ingress", "rego_gateway"],
        "targets": ["sol_vault_drain"],
        "nodes": [
            {"id": "py_http_ingress", "language": "python", "mitigations": ["py:validate_jwt"]},
            {"id": "rego_gateway", "language": "rego", "mitigations": ["rego:deny_unauth"]},
            {"id": "rust_signer", "language": "rust", "mitigations": ["rust:check_nonce"]},
            {"id": "sol_vault_drain", "language": "solidity", "mitigations": []},
        ],
        "edges": [
            {"source": "py_http_ingress", "target": "rust_signer", "language": "python", "mitigations": ["py:rate_limit"]},
            {"source": "rego_gateway", "target": "rust_signer", "language": "rego", "mitigations": ["rego:egress_lock"]},
            {"source": "rust_signer", "target": "sol_vault_drain", "language": "rust", "mitigations": ["sol:timelock"]},
        ],
    }
    clingo_res = mitigation_cutset(graph, use_clingo=True)
    assert clingo_res["status"] == "VERIFIED_BOUNDED"
    assert clingo_res["result"]["optimal"] is True
    # Both attack paths share rust:check_nonce and sol:timelock; lexicographically first single chokepoint is rust:check_nonce.
    assert clingo_res["result"]["picked"] == ["rust:check_nonce"]
    assert set(clingo_res["result"]["languages"]) == {"python", "rego", "rust", "solidity"}

    fallback_res = mitigation_cutset(graph, use_clingo=False)
    assert fallback_res["status"] == "VERIFIED_BOUNDED"
    assert fallback_res["result"]["method"] == "exact_fallback"
    assert fallback_res["result"]["picked"] == clingo_res["result"]["picked"]

    # Simulate Clingo solver unavailability -> automatic deterministic exact fallback!
    def _boom(*_args, **_kwargs):
        raise LogosError("TOOL_UNAVAILABLE", "clingo binary unavailable")

    monkeypatch.setattr(optimize, "run", _boom)
    auto_fallback = mitigation_cutset(graph, use_clingo=True)
    assert auto_fallback["status"] == "VERIFIED_BOUNDED"
    assert auto_fallback["result"]["method"] == "exact_fallback"
    assert auto_fallback["result"]["picked"] == ["rust:check_nonce"]


def test_mitigation_cutset_exact_fallback_matches_clingo_on_random_graphs():
    rng = random.Random(42)
    alphabet = [f"m{i:02d}" for i in range(10)]
    for trial in range(25):
        raw_paths = [
            {"id": f"p{i}", "elements": sorted(rng.sample(alphabet, rng.randint(1, 4)))}
            for i in range(rng.randint(1, 7))
        ]
        doc = {"name": f"rand_{trial}", "paths": raw_paths}
        c_res = mitigation_cutset(doc, use_clingo=True)["result"]
        f_res = mitigation_cutset(doc, use_clingo=False)["result"]
        assert f_res["picked"] == c_res["picked"], (trial, raw_paths)
        assert f_res["optimal"] is True


def test_mitigation_cutset_reports_uncuttable_attack_path():
    graph = {
        "name": "uncuttable_path",
        "entrypoints": ["entry"],
        "targets": ["sink"],
        "edges": [
            {"source": "entry", "target": "sink", "language": "c", "mitigations": []},
        ],
    }
    res = mitigation_cutset(graph)
    assert res["status"] == "REFUTED"
    assert res["result"]["uncuttable"] == ["attack_path_0001"]
    assert res["counterexample"] is not None


# =============================================================================
# BASANOS-227: Stratified Datalog Taint/Reachability over basanos.facts-v1
# =============================================================================


@pytest.mark.tool("souffle")
def test_facts_taint_from_tsv_with_souffle_parity_and_authz_negation(tmp_path):
    # Write basanos.facts-v1 TSV files (mix of headered and headerless TSVs).
    (tmp_path / "entrypoints.tsv").write_text(
        "symbol\tkind\n"
        "http_admin_export\thttp\n"
        "http_public_search\thttp\n"
        "http_sanitized_import\thttp\n",
        encoding="utf-8",
    )
    (tmp_path / "call_edges.tsv").write_text(
        "caller\tcallee\n"
        "http_admin_export\tauthz_require_admin\n"
        "authz_require_admin\tsql_raw_exec\n"
        "http_public_search\tquery_builder\n"
        "query_builder\tsql_raw_exec\n"
        "http_sanitized_import\tescape_sql\n"
        "escape_sql\tsql_raw_exec\n"
        "dead_helper\tsql_raw_exec\n",
        encoding="utf-8",
    )
    (tmp_path / "dataflow_edges.tsv").write_text(
        "source\ttarget\n"
        "http_public_search\tquery_builder\n"
        "query_builder\tsql_raw_exec\n"
        "http_sanitized_import\tescape_sql\n"
        "escape_sql\tsql_raw_exec\n",
        encoding="utf-8",
    )
    (tmp_path / "external_sinks.tsv").write_text(
        "sql_raw_exec\tsql_exec\n",
        encoding="utf-8",
    )
    (tmp_path / "authz_predicates.tsv").write_text(
        "symbol\tpredicate\n"
        "authz_require_admin\trole == admin\n",
        encoding="utf-8",
    )
    (tmp_path / "sanitizers.tsv").write_text("escape_sql\n", encoding="utf-8")

    loaded = load_facts_tsv(tmp_path)
    assert len(loaded["entrypoints"]) == 3

    receipt = evaluate_facts_taint(tmp_path, run_souffle=True)
    assert receipt["status"] == "VERIFIED_BOUNDED"
    assert claims(receipt) == {"stratified_evaluation": "VERIFIED_BOUNDED", "souffle_agrees": "VERIFIED_BOUNDED"}
    assert receipt["result"]["souffle_verified"] is True

    derived = receipt["result"]["derived"]
    # All 3 entrypoints call-reach sql_raw_exec, dead_helper is NOT reachable from any entrypoint.
    assert ["http_admin_export", "sql_raw_exec", "sql_exec"] in derived["reachable_sink"]
    assert ["http_public_search", "sql_raw_exec", "sql_exec"] in derived["reachable_sink"]
    assert all(row[0] != "dead_helper" for row in derived["call_reachable"])

    # Only http_public_search reaches sql_raw_exec BOTH unguarded AND unsanitized!
    assert derived["unguarded_tainted_sink"] == [["http_public_search", "sql_raw_exec", "sql_exec"]]
    findings = receipt["result"]["findings"]
    assert len(findings) == 1
    assert findings[0]["entrypoint"] == "http_public_search"
    assert findings[0]["sink"] == "sql_raw_exec"
    assert any("http_public_search" in leaf for leaf in findings[0]["because"])

    # In enforcement mode (fail_on_unguarded=True), the unguarded sink refutes the gate.
    refuted = evaluate_facts_taint(tmp_path, run_souffle=True, fail_on_unguarded=True)
    assert refuted["status"] == "REFUTED"
    assert claims(refuted)["no_unguarded_tainted_sinks"] == "REFUTED"
    assert refuted["counterexample"]["steps"][0]["state"]["entrypoint"] == "http_public_search"

    # Adding authz guard on query_builder closes the unguarded taint path cleanly!
    (tmp_path / "authz_predicates.tsv").write_text(
        "symbol\tpredicate\n"
        "authz_require_admin\trole == admin\n"
        "query_builder\trequire_tenant_scope\n",
        encoding="utf-8",
    )
    fixed = evaluate_facts_taint(tmp_path, run_souffle=True, fail_on_unguarded=True)
    assert fixed["status"] == "VERIFIED_BOUNDED"
    assert fixed["result"]["findings"] == []


def test_facts_taint_rejects_vacuous_empty_entrypoints():
    res = evaluate_facts_taint({"entrypoints": [], "call_edges": [], "dataflow_edges": [], "external_sinks": [], "authz_predicates": []}, run_souffle=False)
    assert res["status"] == "UNKNOWN_OR_TIMEOUT"
    assert res["error"]["code"] == VACUOUS_SPEC_ERROR


# =============================================================================
# BASANOS-228: Z3 SQL/ORM Tenant-RLS Proof (1-of-12 Sabotage Gate)
# =============================================================================


def _twelve_safe_queries() -> list[dict[str, str]]:
    return [
        {"id": f"repo_query_{i:02d}", "sql": f"SELECT id, title FROM records r WHERE r.id = :id AND r.owner_id = :ctx AND r.slot = {i}"}
        for i in range(1, 13)
    ]


def test_tenant_rls_proves_all_12_compliant_queries():
    receipt = verify_tenant_rls_queries(_twelve_safe_queries())
    assert receipt["status"] == "PROVEN_UNBOUNDED"
    assert receipt["result"]["checked_count"] == 12
    assert len(receipt["result"]["passed"]) == 12
    assert receipt["result"]["violating_queries"] == []
    assert receipt["result"]["inferred_policy"] == {"owner_column": "owner_id", "ctx_param": ":ctx"}


def test_tenant_rls_sabotage_omitting_where_owner_on_1_of_12_catches_exact_query():
    queries = _twelve_safe_queries()
    # Sabotage query #7 by omitting WHERE owner_id = :ctx entirely!
    queries[6] = {"id": "repo_query_07", "sql": "SELECT id, title FROM records r"}

    receipt = verify_tenant_rls_queries(queries)
    assert receipt["status"] == "REFUTED"
    assert len(receipt["result"]["passed"]) == 11
    violating = receipt["result"]["violating_queries"]
    assert [v["id"] for v in violating] == ["repo_query_07"]

    ce = violating[0]["counterexample"]
    assert ce["query_id"] == "repo_query_07"
    assert ce["row_tenant"] == "tenant_a"
    assert ce["ctx_tenant"] == "tenant_b"
    assert ce["row_tenant"] != ce["ctx_tenant"]
    assert ce["row_tenant_value"] != ce["ctx_tenant_value"]
    assert ce["cross_tenant"] is True
    assert receipt["counterexample"]["steps"][0]["state"]["query_id"] == "repo_query_07"


def test_tenant_rls_catches_or_precedence_and_wrong_param_and_supports_pg_rls():
    # OR precedence bypass: (owner_id = :ctx AND status = 'open') OR featured = 1
    or_bypass = verify_tenant_rls_queries([
        {"id": "or_bug", "sql": "SELECT * FROM docs WHERE tenant_id = :ctx_tenant AND active = 1 OR is_featured = 1"},
    ], owner_column="tenant_id", ctx_param=":ctx_tenant")
    assert or_bypass["status"] == "REFUTED"
    assert or_bypass["result"]["violating_queries"][0]["counterexample"]["cross_tenant"] is True

    # Wrong parameter name (not ctx_tenant)
    wrong_param = verify_tenant_rls_queries([
        {"id": "wrong_param", "sql": "SELECT * FROM docs WHERE tenant_id = :requested_tenant"},
    ], owner_column="tenant_id", ctx_param=":ctx_tenant")
    assert wrong_param["status"] == "REFUTED"

    # PostgreSQL current_setting RLS + multi-owner join entity
    pg_ok = verify_tenant_rls_queries([
        {
            "id": "pg_rls_select",
            "sql": "SELECT * FROM invoices WHERE tenant_id = current_setting('app.tenant_id') AND id = :id",
            "owner_column": "tenant_id",
            "ctx_param": "current_setting('app.tenant_id')",
        },
        {
            "id": "multi_owner_link",
            "sql": "SELECT nl FROM NoteLink nl WHERE nl.source.owner_id = :ctx AND nl.target.owner_id = :ctx",
            "owner_columns": ["source.owner_id", "target.owner_id"],
            "ctx_param": ":ctx",
        },
    ])
    assert pg_ok["status"] == "PROVEN_UNBOUNDED"

    # Empty query set fails vacuous
    empty = verify_tenant_rls_queries([])
    assert empty["status"] == "UNKNOWN_OR_TIMEOUT"
    assert empty["error"]["code"] == VACUOUS_SPEC_ERROR


# =============================================================================
# BASANOS-239: Z3 Guard-Witness Seed Synthesis
# =============================================================================


def test_guard_witness_solves_magic_header_branch_and_crc32_checksum():
    """Simulate a LOW_COVERAGE_HANDLER parser guarded by magic header + field branch + IEEE CRC32."""
    def guarded_handler(payload: bytes) -> bool:
        if len(payload) != 12:
            return False
        if payload[0:4] != b"BSN1":
            return False
        version, flags = struct.unpack(">HH", payload[4:8])
        if version != 2 or (flags & 0x00FF) != 0x00A5:
            return False
        expected_crc = struct.unpack(">I", payload[8:12])[0]
        return (zlib.crc32(payload[0:8]) & 0xFFFFFFFF) == expected_crc

    # Random naive fuzz inputs virtually never pass the 80-bit magic + branch + CRC32 barrier.
    rng = random.Random(1)
    assert sum(guarded_handler(rng.randbytes(12)) for _ in range(200)) == 0

    spec = {
        "name": "packet_crc32_blocker",
        "inputs": {"pkt": {"type": "bytes", "length": 12}},
        "guards": [
            {"kind": "magic_header", "input": "pkt", "offset": 0, "magic_ascii": "BSN1"},
            {"kind": "branch", "expr": op("==", op("u16_be", "pkt", 4), 2)},
            {"kind": "branch", "expr": op("==", op("&", op("u16_be", "pkt", 6), 0x00FF), 0x00A5)},
            {"kind": "checksum", "algorithm": "crc32", "input": "pkt", "data_range": [0, 8], "target_offset": 8, "endian": "big"},
        ],
    }
    receipt = synthesize_guard_witness(spec)
    assert receipt["status"] == "PROVEN_UNBOUNDED"
    assert receipt["result"]["satisfiable"] is True
    seed = bytes.fromhex(receipt["result"]["seed_bytes_hex"]["pkt"])
    assert len(seed) == 12
    assert guarded_handler(seed) is True


def test_guard_witness_supports_xor_sum_crc8_crc16_and_refutes_unsat():
    spec = {
        "name": "multi_checksum_and_scalars",
        "inputs": {
            "frame": {"type": "bytes", "length": 8},
            "nonce": {"type": "bv", "bits": 16},
        },
        "guards": [
            {"kind": "magic_header", "input": "frame", "offset": 0, "magic_hex": "cafe"},
            {"kind": "branch", "expr": op("u>", op("byte_at", "frame", 2), 10)},
            {"kind": "checksum", "algorithm": "xor", "input": "frame", "data_range": [0, 4], "target_offset": 4},
            {"kind": "checksum", "algorithm": "crc8", "input": "frame", "data_range": [0, 5], "target_offset": 5},
            {"kind": "checksum", "algorithm": "crc16_ccitt", "input": "frame", "data_range": [0, 6], "target_offset": 6},
            {"kind": "branch", "expr": op("==", op("^", var("nonce"), 0x1234), 0x5678)},
        ],
    }
    receipt = synthesize_guard_witness(spec)
    assert receipt["status"] == "PROVEN_UNBOUNDED"
    raw = bytes(receipt["result"]["seed_bytes"]["frame"])
    assert raw[:2] == b"\xca\xfe"
    assert raw[2] > 10
    assert (raw[0] ^ raw[1] ^ raw[2] ^ raw[3]) == raw[4]
    assert (receipt["result"]["witness"]["nonce"] ^ 0x1234) == 0x5678

    # Unsatisfiable guard is cleanly refuted as unreachable.
    unsat = synthesize_guard_witness({
        "name": "contradiction",
        "inputs": {"x": {"type": "int"}},
        "guards": [
            {"kind": "branch", "expr": op(">", var("x"), 10)},
            {"kind": "branch", "expr": op("<", var("x"), 5)},
        ],
    })
    assert unsat["status"] == "REFUTED"
    assert unsat["result"]["satisfiable"] is False
    assert unsat["counterexample"]["kind"] == "unreachable"

    # Disallowed SMT-LIB 2 command is refused.
    bad_smt = synthesize_guard_witness({
        "name": "bad_smt2",
        "inputs": {"x": {"type": "int"}},
        "guards": [{"kind": "smt2", "smt2": "(eval 1)"}],
    })
    assert bad_smt["status"] == "UNKNOWN_OR_TIMEOUT"
    assert bad_smt["error"]["code"] == "INVALID_DOCUMENT"


# =============================================================================
# BASANOS-242: Bounded Symbolic Invariant Discharge
# =============================================================================


def _ring_kernel(*, off_by_one: bool = False, cap: int = 4) -> dict:
    guard_op = "<=" if off_by_one else "<"
    return {
        "name": "rust_ring_kernel",
        "bound": 6,
        "state": {
            "count": {"type": "u32"},
            "total": {"type": "u32"},
            "cap": {"type": "u32"},
        },
        "inputs": {
            "delta": {"type": "u16", "max": 1000},
        },
        "arrays": {
            "ring_buf": {"length": cap},
        },
        "init": op("and", op("==", var("count"), 0), op("==", var("total"), 0), op("==", var("cap"), cap)),
        "transitions": [
            {
                "name": "push_slot",
                "guard": op(guard_op, var("count"), var("cap")),
                "updates": {
                    "count": op("+", var("count"), 1),
                    "total": op("+", var("total"), var("delta")),
                },
                "array_accesses": [
                    {"array": "ring_buf", "index": var("count"), "op": "write", "label": "ring_buf[count]"},
                ],
            },
            {
                "name": "reset",
                "guard": op(">", var("count"), 0),
                "updates": {"count": 0},
            },
        ],
        "invariants": [
            {"name": "count_within_cap", "expr": op("<=", var("count"), var("cap"))},
        ],
    }


def test_bounded_discharge_proves_overflow_freedom_and_array_bounds():
    receipt = discharge_bounded_invariant(_ring_kernel(off_by_one=False, cap=4))
    assert receipt["status"] == "VERIFIED_BOUNDED"
    assert receipt["result"]["discharged"] is True
    assert receipt["result"]["violation"] is None
    assert claims(receipt) == {
        "integer_overflow_free": "VERIFIED_BOUNDED",
        "array_bounds_safe": "VERIFIED_BOUNDED",
        "count_within_cap": "VERIFIED_BOUNDED",
    }


def test_bounded_discharge_refutes_seeded_off_by_one_array_index_with_witness():
    receipt = discharge_bounded_invariant(_ring_kernel(off_by_one=True, cap=4))
    assert receipt["status"] == "REFUTED"
    assert receipt["result"]["discharged"] is False
    violation = receipt["result"]["violation"]
    assert violation["kind"] == "array_bounds"
    assert violation["step"] == 4
    assert violation["index"] == 4
    assert violation["length"] == 4
    assert violation["off_by_one"] is True
    assert claims(receipt)["array_bounds_safe"] == "REFUTED"
    assert receipt["counterexample"] is not None
    assert receipt["counterexample"]["minimal"] is True


def test_bounded_discharge_refutes_seeded_u8_integer_overflow():
    overflow_kernel = {
        "name": "u8_accumulator",
        "bound": 3,
        "state": {"acc": {"type": "u8"}},
        "inputs": {"inc": {"type": "u8", "min": 1, "max": 50}},
        "init": op("==", var("acc"), 240),
        "transitions": [
            {
                "name": "add_unchecked",
                "guard": True,
                "updates": {"acc": op("+", var("acc"), var("inc"))},
            }
        ],
    }
    receipt = discharge_bounded_invariant(overflow_kernel)
    assert receipt["status"] == "REFUTED"
    assert claims(receipt)["integer_overflow_free"] == "REFUTED"
    violation = receipt["result"]["violation"]
    assert violation["kind"] == "overflow"
    assert violation["step"] == 0
    assert violation["value"] > 255
    assert violation["bounds"] == [0, 255]


# =============================================================================
# BASANOS-252: Budgeted Clingo monitor-placement
# =============================================================================


def test_monitor_placement_optimizes_deduplicated_coverage_under_multi_budget_and_tags_costs():
    monitors = [
        {
            "id": "tetragon_exec",
            "target": "phylax_tetragon",
            "covered_threats": ["T1_shell", "T2_ptrace"],
            "costs": {"latency_ms": 4.5, "cpu_pct": 2.0, "gas": 0},
            "cost_provenance": {"latency_ms": "measured", "cpu_pct": "estimated", "gas": "measured"},
            "dry_run": {"tp_rate": 1.0, "fp_count": 0, "verified": True},
        },
        {
            "id": "otlp_rls_span",
            "target": "otlp_span",
            "covered_threats": ["T2_ptrace", "T3_rls_leak", "T4_egress"],
            "costs": {"latency_ms": 6.0, "cpu_pct": 3.5, "gas": 0},
            # Omit cost_provenance -> fail-transparent defaults to "estimated"!
            "dry_run": {"tp_pct": 100, "fp": 0},
        },
        {
            "id": "evm_invariant_watcher",
            "target": "evm",
            "covered_threats": ["T5_reentrancy", "T6_oracle_lag"],
            "costs": {"latency_ms": 8.0, "cpu_pct": 1.5, "gas": 45000},
            "cost_provenance": {"latency_ms": "measured", "cpu_pct": "measured", "gas": "measured"},
            "dry_run": {"tp": 5, "tp_total": 5, "fp_count": 0},
        },
    ]
    budget = {"latency_ms": 14.5, "cpu_pct": 6.0, "gas": 50000}

    clingo_res = solve_monitor_placement(monitors, budget, use_clingo=True)
    assert clingo_res["status"] == "VERIFIED_BOUNDED"
    # otlp_rls_span (3 threats, 6ms) + evm_invariant_watcher (2 threats, 8ms) = 5 unique threats in 14.0ms <= 14.5ms!
    # vs tetragon_exec + otlp_rls_span = 4 unique threats (T2 overlaps) in 10.5ms.
    assert clingo_res["result"]["picked"] == ["otlp_rls_span", "evm_invariant_watcher"]
    assert clingo_res["result"]["coverage_score"] == 5
    assert clingo_res["result"]["covered_threats"] == ["T2_ptrace", "T3_rls_leak", "T4_egress", "T5_reentrancy", "T6_oracle_lag"]
    assert clingo_res["result"]["totals"] == {"cpu_pct": 5.0, "gas": 45000.0, "latency_ms": 14.0}
    assert clingo_res["result"]["has_estimated_costs"] is True

    by_id = {row["id"]: row for row in clingo_res["result"]["selected"]}
    assert by_id["otlp_rls_span"]["has_estimated_costs"] is True
    assert by_id["otlp_rls_span"]["cost_provenance"] == {
        "cpu_pct": "estimated",
        "gas": "estimated",
        "latency_ms": "estimated",
    }
    assert by_id["evm_invariant_watcher"]["has_estimated_costs"] is False
    assert by_id["evm_invariant_watcher"]["cost_provenance"] == {
        "cpu_pct": "measured",
        "gas": "measured",
        "latency_ms": "measured",
    }

    # Verify exact parity with deterministic branch-and-bound fallback!
    fallback_res = solve_monitor_placement(monitors, budget, use_clingo=False)
    assert fallback_res["status"] == "VERIFIED_BOUNDED"
    assert fallback_res["result"]["method"] == "exact_fallback"
    assert fallback_res["result"]["picked"] == clingo_res["result"]["picked"]
    assert fallback_res["result"]["coverage_score"] == clingo_res["result"]["coverage_score"]


@pytest.mark.parametrize(
    ("bad_dry_run", "expected_fragment"),
    [
        ({"tp_rate": 0.9, "fp_count": 0}, "tp_rate"),
        ({"tp_rate": 1.0, "fp_count": 1}, "fp=1"),
        ({"tp_rate": 1.0, "fp_count": 0, "verified": False}, "dry_run_verified is false"),
        ({}, "missing dry-run true-positive"),
    ],
)
def test_monitor_placement_refuses_unverified_monitors_fail_closed(bad_dry_run, expected_fragment):
    monitors = [
        {
            "id": "good_mon",
            "covered_threats": ["T1"],
            "costs": {"latency_ms": 2},
            "dry_run": {"tp_rate": 1.0, "fp_count": 0},
        },
        {
            "id": "bad_mon",
            "covered_threats": ["T1", "T2", "T3"],
            "costs": {"latency_ms": 1},
            "dry_run": bad_dry_run,
        },
    ]
    refused = solve_monitor_placement(monitors, {"latency_ms": 10})
    assert refused["status"] == "REFUTED"
    assert refused["error"]["code"] == "UNVERIFIED_MONITOR_ERROR"
    assert refused["result"]["picked"] == []
    assert [r["id"] for r in refused["result"]["rejected"]] == ["bad_mon"]
    assert any(expected_fragment in reason for reason in refused["result"]["rejected"][0]["rejection_reasons"])

    # With allow_partial=True, bad_mon is excluded and only good_mon is placed.
    partial = solve_monitor_placement(monitors, {"latency_ms": 10}, allow_partial=True)
    assert partial["status"] == "VERIFIED_BOUNDED"
    assert partial["result"]["picked"] == ["good_mon"]
    assert [r["id"] for r in partial["result"]["rejected"]] == ["bad_mon"]


def test_public_exports_present():
    for symbol in (
        "VACUOUS_SPEC_ERROR",
        "check_design_model",
        "detect_vacuous_spec",
        "mitigation_cutset",
        "load_facts_tsv",
        "evaluate_facts_taint",
        "verify_tenant_rls_queries",
        "synthesize_guard_witness",
        "discharge_bounded_invariant",
        "solve_monitor_placement",
    ):
        assert hasattr(assurance, symbol)
