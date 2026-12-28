import argparse
import asyncio
import json
import os
import shutil
import socket
import ssl
import subprocess
import sys
import threading

import httpx
import pytest
from conftest import ROOT, fixture
from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client

from logos.catalog import Catalog
from logos.contracts import LogosError, canonical
from logos.counterexample import export
from logos.mcp import server
from logos.mcp.access import CHECK, LOCAL, Caller, Tokens
from logos.mcp.tools import SPILL_BYTES, TOOLS, Service

ALL = {
    "run_model_check",
    "run_z3_check",
    "run_lean_proof",
    "verify_datalog_equivalence",
    "solve_cutset_or_frontier",
    "verify_steganos_attestation",
    "check_contract_drift",
    "read_result",
    "check_design_model",
    "solve_mitigation_cutset",
    "evaluate_facts_taint",
    "verify_tenant_rls",
    "synthesize_guard_witness",
    "discharge_bounded_invariant",
    "solve_monitor_placement",
    "match_longtail_mev_archetypes",
    "solve_logos_envelope",
    "prove_alpha_spec_safety",
    "lower_mev_sizing_u256",
    "check_hw_security",
    "solve_hw_switching_envelope",
    "verify_pcb_power_tree",
    "diff_policy_reachability",
    "plan_modulo_cycle",
    "filter_career_vacancies",
    "check_modulo_custody",
    "check_chora_arch_firewall",
    "preflight_chora_falsify",
    "synthesize_chora_clamps",
    "emit_chora_model",
    "check_arch",
    "check_lean",
    "solve_highs",
    "rank_inbox_blockers",
    "check_normative_rules",
    "run_hw_formal_lec",
    "emit_rdl",
    "run_bitemporal_kg_rules",
    "verify_laplace_snapshot_store",
    "export_laplace_schedule",
}
TOKEN, WEAK = "a" * 40, "b" * 40


@pytest.fixture
def service(tmp_path):
    return Service(Catalog(), tmp_path / "spill")


@pytest.fixture
def ask(service):
    return lambda name, **given: server.run(service, LOCAL, name, given)


def refuted_model():
    """It breaks after 30 coins, which makes the receipt a long one."""
    model = json.loads(json.dumps(fixture("model_turnstile.json")).replace('{"var": "coins"}, 3', '{"var": "coins"}, 30'))
    model["variables"]["coins"]["max"] = 30
    model["properties"][0]["expr"] = {"op": "<", "args": [{"var": "coins"}, 30]}
    return model


def everything(ask, digest, **more):
    text, offset = "", 0
    while offset is not None:
        page = ask("read_result", digest=digest, offset=offset, **more)
        text, offset = text + page["text"], page["next"]
    return text


def test_every_tool_answers(ask):
    assert set(TOOLS) == ALL
    assert ask("run_model_check", model=fixture("model_turnstile.json"))["status"] == "VERIFIED_BOUNDED"
    assert ask("run_z3_check", smt2="(declare-const violation Bool)(assert (not violation))")["status"] == "PROVEN_UNBOUNDED"
    assert ask("verify_datalog_equivalence", check=fixture("datalog_reachability.json"))["status"] == "VERIFIED_BOUNDED"
    assert ask("solve_cutset_or_frontier", problem={"contract": "logos.opt-problem-v1", "name": "n", "kind": "cutset", "paths": [{"id": "1", "elements": ["a"]}]})["result"]["picked"] == ["a"]
    assert ask("verify_steganos_attestation", check={
        "contract": "logos.steganos-check-v1",
        "name": "tlp-green-ok",
        "kind": "tlp_disclosure",
        "tlp_disclosure": {
            "target_tlp": "GREEN",
            "disclosed_spans": [{"span_id": "s1", "source_tlp": "RED", "redacted": True, "commitment": "sha256:" + "a" * 64}],
        },
    })["status"] == "PROVEN_UNBOUNDED"
    assert ask("check_contract_drift", run=False)["freshness"] == "UNCHECKED"
    assert ask("check_design_model", model=fixture("model_turnstile.json"))["status"] == "VERIFIED_BOUNDED"
    assert ask(
        "solve_mitigation_cutset",
        attack_graph={"name": "m", "paths": [{"id": "p1", "elements": ["fix_auth"]}]},
    )["result"]["picked"] == ["fix_auth"]
    assert ask(
        "evaluate_facts_taint",
        facts={
            "entrypoints": [["api_get"]],
            "call_edges": [["api_get", "db_exec"]],
            "dataflow_edges": [["api_get", "db_exec"]],
            "external_sinks": [["db_exec", "sql"]],
            "authz_predicates": [],
        },
        run_souffle=False,
    )["status"] == "VERIFIED_BOUNDED"
    assert ask(
        "verify_tenant_rls",
        queries=["SELECT * FROM items WHERE owner_id = :ctx"],
    )["status"] == "PROVEN_UNBOUNDED"
    assert ask(
        "synthesize_guard_witness",
        predicate_spec={
            "name": "g",
            "inputs": {"x": {"type": "int", "min": 0, "max": 100}},
            "guards": [{"kind": "branch", "expr": {"op": "==", "args": [{"var": "x"}, 42]}}],
        },
    )["result"]["witness"] == {"x": 42}
    assert ask(
        "discharge_bounded_invariant",
        kernel_spec={
            "name": "k",
            "bound": 2,
            "state": {"c": {"type": "u8"}},
            "init": {"op": "==", "args": [{"var": "c"}, 0]},
            "transitions": [{"name": "inc", "guard": {"op": "<", "args": [{"var": "c"}, 5]}, "updates": {"c": {"op": "+", "args": [{"var": "c"}, 1]}}}],
        },
    )["status"] == "VERIFIED_BOUNDED"
    assert ask(
        "solve_monitor_placement",
        monitors=[{"id": "m1", "covered_threats": ["t1"], "costs": {"latency_ms": 2}, "dry_run": {"tp_rate": 1.0, "fp_count": 0}}],
        budget={"latency_ms": 5},
    )["result"]["picked"] == ["m1"]
    assert ask(
        "match_longtail_mev_archetypes",
        facts={
            "external_callable": [["Pool.swap"]],
            "fork_delta_modified": [["Pool.swap"]],
            "writes_reserve_or_fee": [["Pool.swap"]],
        },
        run_souffle=False,
    )["status"] == "VERIFIED_BOUNDED"
    assert ask(
        "solve_logos_envelope",
        archetype_spec={
            "archetype": "LT-02",
            "bounty_bps": 500,
            "gas_cost_wei": "1000000000000000",
            "max_input_wad": "10000000000000000000",
        },
    )["status"] == "VERIFIED_BOUNDED"
    assert ask(
        "prove_alpha_spec_safety",
        alpha_spec={
            "spec_id": "mcp-smoke-alpha",
            "numeraire": "WETH",
            "execution_plan": {
                "atomic_steps": [
                    {"op": "flash_borrow", "asset": "WETH", "amount_var": "$opt_size"},
                    {"op": "call_target", "to": "0x7f4c8b1029d02a14c891e4f0a83e2b1d45c091a2", "selector": "0x3ccfd60b"},
                    {"op": "assert_post_invariants", "min_net_profit_wei": "4000000000000000", "zero_residual_approvals": True},
                ]
            },
        },
    )["status"] == "PROVEN_UNBOUNDED"
    assert ask(
        "lower_mev_sizing_u256",
        sizing_spec={
            "family": "concave_quadratic",
            "linear_coeff_wad": "50000000000000000",
            "quadratic_coeff_wad": "1000000000000000",
            "min_wad": "100000000000000000",
            "max_wad": "50000000000000000000",
        },
    )["status"] == "VERIFIED_BOUNDED"
    assert ask(
        "check_hw_security",
        facts={
            "signal_clock": [["s1", "clk_a"], ["s2", "clk_b"]],
            "signal_width": [["s1", 16]],
            "signal_flow": [["s1", "s2"]],
            "cdc_sync_edge": [["s1", "s2", "gray"]],
        },
        run_souffle=False,
    )["status"] == "VERIFIED_BOUNDED"
    assert ask(
        "solve_hw_switching_envelope",
        rtl_spec={
            "design_id": "mcp-smoke-rtl",
            "vdd_nominal_v": 1.8,
            "target_freq_mhz": 250.0,
            "burst_duration_cycles": 64,
            "blocks": [{"id": "aes_core", "capacitance_pf": 120.0, "active_toggle_alpha": 0.45}],
        },
    )["status"] == "VERIFIED_BOUNDED"
    assert ask(
        "verify_pcb_power_tree",
        power_tree={
            "rails": [
                {"id": "VIN_5V", "voltage_v": 5.0},
                {"id": "VDD_3V3", "voltage_v": 3.3, "parent": "VIN_5V"},
            ],
            "io_crossings": [{"net": "LED_EN", "src_rail": "VDD_3V3", "dst_rail": "VDD_3V3"}],
        },
    )["status"] == "VERIFIED_BOUNDED"
    assert ask(
        "diff_policy_reachability",
        current_policy={
            "physical_ram_mib": 16384,
            "cgroup_slices": {"oikos-core.slice": {"memory_max_mib": 1536}},
            "sandboxes": [{"id": "cell1", "custody_tier": "engagement_airgap", "network": "none"}],
        },
        proposed_policy={
            "physical_ram_mib": 16384,
            "cgroup_slices": {"oikos-core.slice": {"memory_max_mib": 1536}},
            "sandboxes": [{"id": "cell1", "custody_tier": "engagement_airgap", "network": "none"}],
        },
    )["status"] == "VERIFIED_BOUNDED"
    assert ask(
        "plan_modulo_cycle",
        cycle_spec={
            "cycle_id": "2026-W52-smoke",
            "days": 5,
            "max_work_hours_per_day": 8.0,
            "min_sleep_recovery_hours_per_day": 7.5,
            "tasks": [{"id": "t1", "duration_hours": 4.0, "epic_id": "E1", "requires_deep_work": True}],
        },
    )["status"] == "VERIFIED_BOUNDED"
    assert ask(
        "check_modulo_custody",
        plugins=[{
            "plugin_number": 1,
            "id": "notes.markdown_editor",
            "runtime": {"plugin_type": "INTERNAL"},
            "custody": {"role": "core_vault_entity"},
            "imports": ["@modulo/core"],
        }],
        run_souffle=False,
    )["status"] == "VERIFIED_BOUNDED"
    assert ask(
        "check_chora_arch_firewall",
        sources={
            "src/core/vm.cpp": "#include <cstdint>\n#include <cmath>\nint add(int a, int b) { return a + b; }\n",
            "CMakeLists.txt": "add_library(chora_core STATIC src/core/vm.cpp)\ntarget_compile_options(chora_core PRIVATE -ffp-contract=off -fno-fast-math)\n",
        },
        run_souffle=False,
    )["status"] == "VERIFIED_BOUNDED"
    assert ask(
        "preflight_chora_falsify",
        model=fixture("model_turnstile.json"),
    )["status"] == "VERIFIED_BOUNDED"
    assert ask(
        "synthesize_chora_clamps",
        model={
            "contract": "logos.model-v1",
            "name": "mcp_lease_smoke",
            "variables": {
                "lease_timeout_ms": {"type": "int", "min": 10, "max": 300},
                "max_gc_pause_ms": {"type": "int", "min": 1, "max": 50},
                "phase": {"type": "enum", "values": ["idle", "stalled"]},
                "elapsed_ms": {"type": "int", "min": 0, "max": 300},
            },
            "init": {"op": "and", "args": [
                {"op": "==", "args": [{"var": "phase"}, "idle"]},
                {"op": "==", "args": [{"var": "elapsed_ms"}, 0]},
            ]},
            "actions": [
                {
                    "name": "gc_pause",
                    "guard": {"op": "==", "args": [{"var": "phase"}, "idle"]},
                    "effect": {
                        "phase": "stalled",
                        "elapsed_ms": {"op": "*", "args": [3, {"var": "max_gc_pause_ms"}]},
                    },
                }
            ],
            "properties": [
                {
                    "name": "no_lease_expiry",
                    "kind": "invariant",
                    "expr": {"op": "<=", "args": [{"var": "elapsed_ms"}, {"var": "lease_timeout_ms"}]},
                }
            ],
        },
    )["status"] == "PROVEN_UNBOUNDED"
    assert ask(
        "emit_chora_model",
        model=fixture("model_turnstile.json"),
        include_rust_guards=False,
    )["status"] == "VERIFIED_BOUNDED"
    assert ask(
        "check_arch",
        pack_id="pack-modulo-custody-v1",
        facts={
            "plugin_manifest": [[1, "notes.markdown_editor", "INTERNAL", "core_vault_entity", "TLP:GREEN"]],
            "plugin_import": [["notes.markdown_editor", "@modulo/core", "src/index.ts", 1]],
            "registered_plugin_count": [[1]],
        },
        use_aot=False,
    )["status"] == "CLEAN"
    assert ask(
        "solve_highs",
        problem={
            "name": "mcp_lp_smoke",
            "sense": "max",
            "variables": [{"name": "x", "type": "continuous", "lb": 0, "ub": 10, "cost": 3.0}],
            "constraints": [{"name": "c1", "coeffs": {"x": 1.0}, "sense": "<=", "rhs": 4.0}],
        },
    )["status"] == "OPTIMAL_SAT"
    assert ask(
        "rank_inbox_blockers",
        items=[
            {"id": "task_a", "priority": 2, "blocks": ["task_b"]},
            {"id": "task_b", "priority": 5, "blocks": []},
        ],
    )["status"] == "OPTIMAL_SAT"
    assert ask(
        "check_normative_rules",
        normative_spec={
            "kind": "spdx_matrix",
            "outbound_license": "MIT",
            "components": [{"name": "z3", "spdx_id": "MIT", "linking": "dynamic"}],
        },
    )["status"] == "PROVEN_UNBOUNDED"
    assert ask(
        "run_hw_formal_lec",
        hw_spec={
            "design_id": "mcp_cnt",
            "mode": "prove",
            "bit_width": 8,
            "max_safe_value": 100,
            "wrap_guard": True,
            "sva_source": "module m; cover property (@(posedge clk) en); assert property (@(posedge clk) reg <= 100); endmodule",
        },
    )["status"] == "PROVEN_UNBOUNDED"
    assert ask(
        "emit_rdl",
        rdl={
            "name": "mcp_ctrl",
            "registers": [{"name": "CTRL", "offset": 0, "fields": [{"name": "en", "lsb": 0, "msb": 0, "access": "rw", "reset": 0}]}],
        },
    )["status"] == "PROVEN_UNBOUNDED"
    assert ask(
        "run_bitemporal_kg_rules",
        pack_id="ownership_rollup",
        facts={
            "as_of": [["2026-12-25"]],
            "ownership_edge": [["a1", "holdco", "subco", 80, "2026-01-01"]],
            "sanctioned": [["holdco"]],
        },
    )["status"] == "VERIFIED_BOUNDED"
    assert ask(
        "check_lean",
        main="M",
        modules={"M": "theorem smoke_ok : 2 + 2 = 4 := rfl"},
    )["status"] == "PROVEN_UNBOUNDED"
    snap_c_smoke = (
        '#include "ab_superblock.h"\n'
        "int snapshot_store_init(snapshot_store_t* store, fat_block_device_t* dev, uint32_t base_sector, uint32_t slot_sectors) {\n"
        "  uint32_t needed = SNAPSHOT_SB_SECTORS + 2 * slot_sectors;\n"
        "  if ((uint64_t)base_sector + needed > dev->total_sectors) return SNAPSHOT_ERR_PARAM;\n"
        "  return SNAPSHOT_OK;\n"
        "}\n"
        "static int read_superblock(snapshot_store_t* store, snapshot_superblock_t* out) { return ab_load(store->dev, store->base_sector, 0, 0); }\n"
        "static int write_superblock(snapshot_store_t* store, const snapshot_superblock_t* sb) { return ab_commit(store->dev, store->base_sector, sb, sizeof(*sb)); }\n"
        "int snapshot_store_clear(snapshot_store_t* store) { return ab_commit(store->dev, store->base_sector, 0, 0); }\n"
        "int snapshot_store_begin(snapshot_store_t* store, uint64_t epoch, snapshot_writer_t* writer) { uint32_t inactive = sb.active_slot ^ 1u; return SNAPSHOT_OK; }\n"
        "int snapshot_store_commit(snapshot_writer_t* writer) { dev_write(store, writer->slot_base, 1, sec); return write_superblock(store, &sb); }\n"
        "int snapshot_store_load(snapshot_store_t* store, snapshot_reader_t* reader) {\n"
        "  if (!superblock_valid(&sb)) return -5;\n"
        "  if (sh.epoch != sb.epoch) return -5;\n"
        "  if (sh.slot_crc != sb.slot_crc) return -6;\n"
        "  return validate_slot(store, slot_base, &sh);\n"
        "}\n"
    )
    assert ask(
        "verify_laplace_snapshot_store",
        snapshot_store_c=snap_c_smoke,
        run_lean=False,
        run_cbmc=False,
    )["status"] == "PROVEN_UNBOUNDED"
    smoke_witness = {
        "contract": "logos.witness-v1",
        "schema": "logos.witness-v1",
        "witness_kind": "state_trace",
        "model": "SuperblockRecovery",
        "property": "CheckpointSurvives",
        "steps": [
            {"index": 0, "action": None, "state": {"epoch": 0, "durable": 0}},
            {"index": 1, "action": "PowerCut", "state": {"epoch": 1, "durable": 1, "fault_kind": "power_cut_drop_unflushed"}},
        ],
        "digest": "sha256:" + "a" * 64,
    }
    assert ask(
        "export_laplace_schedule",
        witness=smoke_witness,
    )["status"] == "VERIFIED_BOUNDED"


@pytest.mark.tool("lean", "tlc")
def test_the_stored_proofs_run(ask):
    assert ask("run_model_check", proof="GenerationFencing")["status"] == "VERIFIED_BOUNDED"
    assert ask("run_lean_proof", modules={"M": "theorem x : 1 = 1 := rfl"}, main="M")["status"] == "PROVEN_UNBOUNDED"
    assert ask("run_lean_proof", modules={"M": "theorem x : 1 = 2 := sorry"})["error"]["code"] == "UNPROVEN_AXIOM"
    assert ask("run_z3_check", proof="GenerationFencing")["error"]["code"] == "INVALID_DOCUMENT"
    cfg = "INIT Init\nNEXT Next\nINVARIANT P"
    assert ask("run_model_check", tla="---- MODULE S ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nP == x < 2\n====", cfg=cfg, module="S")["status"] == "VERIFIED_BOUNDED"


def test_a_long_result_is_put_aside(ask):
    found = ask("run_model_check", model=refuted_model())
    assert len(canonical(found)) <= SPILL_BYTES
    assert (found["status"], found["counterexample"]["steps"], found["counterexample"]["minimal"]) == ("REFUTED", 30, True)
    whole = json.loads(everything(ask, found["spilled"]))
    assert whole["counterexample"]["steps"][-1]["state"]["coins"] == 30
    transcript = json.loads(everything(ask, found["counterexample"]["digest"], export="laplace"))
    assert transcript["schema"] == "laplace.fault-transcript-v1"
    assert [e["op"] for e in transcript["scenario"]["events"]] == ["coin"] * 30
    assert transcript["source"]["counterexample"] == whole["counterexample"]["digest"]
    assert transcript["digest"].startswith("sha256:")


def test_what_goes_wrong_is_unknown_or_an_error(ask, service):
    assert ask("run_model_check", model={"contract": "x"})["status"] == "UNKNOWN_OR_TIMEOUT"
    assert ask("run_z3_check", smt2="(eval 1)")["error"]["code"] == "INVALID_DOCUMENT"
    assert ask("check_contract_drift", proofs=["../x"])["error"]["code"] == "UNKNOWN_PROOF"
    for name, given, why in [("nothing", {}, "no tool"), ("run_z3_check", {"smt2": 3}, "arguments are wrong"), ("run_z3_check", {"path": "/etc/passwd"}, "arguments are wrong"),
                             ("read_result", {"digest": "../../x"}, "INVALID_DOCUMENT"), ("read_result", {"digest": "sha256:" + "0" * 64}, "UNKNOWN_RESULT")]:
        with pytest.raises(server.ToolError, match=why):
            ask(name, **given)
    with pytest.raises(server.ToolError, match="needs the scope"):
        server.run(service, Caller("weak", frozenset({CHECK})), "run_lean_proof", {})


def test_tokens(tmp_path):
    path = tmp_path / "tokens.json"

    def write(value, mode=0o600):
        path.write_text(json.dumps(value))
        path.chmod(mode)
        os.utime(path, ns=(0, path.stat().st_mtime_ns + 1_000_000))
        return Tokens(path)

    good = {TOKEN: {"client_id": "praxis", "scopes": [CHECK]}}
    tokens = write(good)
    assert tokens.caller(TOKEN) == Caller("praxis", frozenset({CHECK})) and tokens.caller("") is None and tokens.caller(TOKEN[1:]) is None
    write({WEAK: good[TOKEN]})
    assert tokens.caller(TOKEN) is None and tokens.caller(WEAK) is not None
    for bad, mode in [({}, 0o600), ({"short": good[TOKEN]}, 0o600), ({TOKEN: {"client_id": "x", "scopes": ["all"]}}, 0o600), (good, 0o644)]:
        with pytest.raises(LogosError):
            write(bad, mode).load()
        assert write(bad, mode).caller(TOKEN) is None
    path.unlink()
    assert tokens.caller(WEAK) is None


def test_http(service, tmp_path):
    path = tmp_path / "tokens.json"
    path.write_text(json.dumps({TOKEN: {"client_id": "a", "scopes": [CHECK]}}))
    path.chmod(0o600)
    app = server.application(service, Tokens(path))
    headers = {"Authorization": f"Bearer {TOKEN}", "Accept": "application/json, text/event-stream"}

    async def go():
        async with app.router.lifespan_context(app), httpx.AsyncClient(transport=httpx.ASGITransport(app), base_url="http://127.0.0.1:8300") as client:
            def send(method, params, given=headers):
                return client.post("/mcp", headers=given, json={"jsonrpc": "2.0", "id": 1, "method": method, "params": params})

            for wrong in ({}, {"Authorization": f"Bearer {WEAK}"}, {"Authorization": f"Basic {TOKEN}"}):
                assert (await send("tools/list", {}, wrong)).status_code == 401
            assert (await client.get("/mcp", headers=headers)).status_code == 405
            listed = (await send("tools/list", {})).json()["result"]["tools"]
            assert {t["name"] for t in listed} == {n for n in ALL if TOOLS[n].scope == CHECK}
            denied = (await send("tools/call", {"name": "run_z3_check", "arguments": {"smt2": ""}})).json()["result"]
            assert denied["isError"] and "scope" in denied["content"][0]["text"]
            good = (await send("tools/call", {"name": "check_contract_drift", "arguments": {"run": False}})).json()["result"]
            assert good["structuredContent"]["promotable"] is False
            assert (await client.get("/health")).status_code == 200
    asyncio.run(go())


def test_http_without_tls_stays_on_this_machine(tmp_path):
    for wrong in (["--http"], ["--http", "--tokens", "x", "--host", "0.0.0.0"], ["--http", "--tokens", "x", "--cert", "y"]):
        with pytest.raises(SystemExit):
            server.main(wrong)


@pytest.mark.skipif(not shutil.which("openssl"), reason="makes its certificates with openssl")
def test_mutual_tls_and_a_health_port_without(service, tmp_path):
    """As in the cluster: a caller without a certificate of the CA gets nowhere, the kubelet only sees /health."""
    def certificate(name, *signed):
        subprocess.run(["openssl", "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1", "-nodes", "-days", "2", "-subj", f"/CN={name}",
                        "-keyout", tmp_path / f"{name}.key", "-out", tmp_path / f"{name}.crt", *signed], check=True, capture_output=True)

    def free():
        with socket.socket() as probe:
            probe.bind(("127.0.0.1", 0))
            return probe.getsockname()[1]

    authority = ["-addext", "keyUsage=critical,keyCertSign,cRLSign"]  # Python 3.13 insists on it
    certificate("ca", *authority)
    certificate("other", *authority)
    signed = ["-CA", tmp_path / "ca.crt", "-CAkey", tmp_path / "ca.key", "-addext", "basicConstraints=critical,CA:FALSE"]
    certificate("server", *signed, "-addext", "subjectAltName=IP:127.0.0.1")
    certificate("client", *signed)
    tokens = tmp_path / "tokens.json"
    tokens.write_text(json.dumps({TOKEN: {"client_id": "praxis", "scopes": [CHECK]}}))
    tokens.chmod(0o600)
    options = argparse.Namespace(host="127.0.0.1", port=free(), health_port=free(), tokens=tokens, cert=tmp_path / "server.crt", key=tmp_path / "server.key", client_ca=tmp_path / "ca.crt")

    def caller(name=None):
        context = ssl.create_default_context(cafile=str(tmp_path / "ca.crt"))
        if name:
            context.load_cert_chain(tmp_path / f"{name}.crt", tmp_path / f"{name}.key")
        return httpx.AsyncClient(verify=context, base_url=f"https://127.0.0.1:{options.port}")

    async def go():
        stop = asyncio.Event()
        serving = asyncio.create_task(server.serve_http(service, options, stop))
        try:
            async with httpx.AsyncClient(base_url=f"http://127.0.0.1:{options.health_port}") as kubelet:
                for _ in range(100):
                    try:
                        assert (await kubelet.get("/health")).status_code in (200, 503)
                        break
                    except httpx.ConnectError:
                        await asyncio.sleep(0.05)
                assert (await kubelet.post("/mcp", headers={"Authorization": f"Bearer {TOKEN}"})).status_code == 404
            headers = {"Authorization": f"Bearer {TOKEN}", "Accept": "application/json, text/event-stream"}
            question = {"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": "check_contract_drift", "arguments": {"run": False}}}
            async with caller("client") as client:
                assert (await client.post("/mcp", json=question)).status_code == 401  # the certificate alone is not enough
                assert (await client.post("/mcp", headers=headers, json=question)).json()["result"]["structuredContent"]["freshness"] == "UNCHECKED"
            for name in (None, "other"):
                async with caller(name) as stranger:
                    with pytest.raises(httpx.TransportError):
                        await stranger.post("/mcp", headers=headers, json=question)
        finally:
            stop.set()
            await serving
    asyncio.run(go())


def test_a_short_answer_names_the_receipts_a_gate_needs(service):
    """Praxis takes at most eight proofs and wants the receipt of each."""
    proofs = [{"id": f"proof-{i}", "status": "VERIFIED_BOUNDED", "freshness": "FRESH", "receipt_id": f"sha256:{i:064}", "why": "x" * 200} for i in range(12)]
    short = service.answer({"freshness": "FRESH", "promotable": True, "proofs": proofs})
    assert [p["receipt_id"] for p in short["proofs"]] == [p["receipt_id"] for p in proofs[:8]]
    assert len(service.kept(short["spilled"])["proofs"]) == 12


def test_an_agent_over_stdio():
    """LOGOS-008: ask, get the digest of the minimized counterexample, fetch the schedule."""
    async def go():
        parameters = StdioServerParameters(command=sys.executable, args=["-m", "logos.cli", "serve"], cwd=str(ROOT))
        async with stdio_client(parameters) as (read, write), ClientSession(read, write) as session:
            await session.initialize()
            assert {t.name for t in (await session.list_tools()).tools} == ALL
            found = (await session.call_tool("run_model_check", {"model": refuted_model()})).structuredContent
            page = (await session.call_tool("read_result", {"digest": found["counterexample"]["digest"], "export": "text"})).structuredContent
            assert "coins = 30" in page["text"]
    asyncio.run(go())


def test_only_so_many_solvers_at_once(service, monkeypatch):
    service.room = threading.BoundedSemaphore(1)
    running, most = 0, 0
    lock = threading.Lock()

    def slow(*_, **__):
        nonlocal running, most
        with lock:
            running += 1
            most = max(most, running)
        threading.Event().wait(0.02)
        with lock:
            running -= 1
        return {"status": "x"}
    monkeypatch.setattr("logos.mcp.tools.check_document", slow)
    threads = [threading.Thread(target=server.run, args=(service, LOCAL, "run_model_check", {"model": {"contract": "logos.model-v1"}})) for _ in range(5)]
    [t.start() for t in threads]
    [t.join() for t in threads]
    assert most == 1


def test_exports_refuse_what_was_changed(ask):
    run = json.loads(everything(ask, ask("run_model_check", model=refuted_model())["counterexample"]["digest"]))
    assert compile(export.export(run, "pytest"), "test", "exec")
    assert json.loads(export.export(run, "audit-core"))["steps"][0]["action"] == "coin"
    with pytest.raises(LogosError, match="does not have the digest"):
        export.export({**run, "property": "other"}, "text")
    with pytest.raises(LogosError, match="no counterexample"):
        export.export({"contract": "logos.receipt-v1", "counterexample": None}, "text")
