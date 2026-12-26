"""Tests for ``logos check-arch --all-repos --manifest`` (v1.0.0 Gate 1)."""

from __future__ import annotations

import json
from pathlib import Path

from logos import cli
from logos.kernel import check_arch_all_repos


def _seed_minimal_workspace(tmp_path: Path, *, bad_plugin_id: bool = False, swap_enabled: bool = False) -> tuple[Path, Path]:
    # Minimal Modulo 200-plugin closed-world registry with exact pack counts
    modulo = tmp_path / "Modulo" / "shared" / "plugins"
    modulo.mkdir(parents=True)
    plugins = []
    num = 1
    pack_plan = [
        ("physical", 8),
        ("lab_bench", 6),
        ("core_ops", 14),
        ("inbox", 12),
        ("execution", 14),
        ("notes", 14),
        ("finance", 14),
        ("knowledge", 14),
        ("engineering", 16),
        ("security_intel", 12),
        ("workflows", 14),
        ("data_science", 12),
        ("legal_gov", 10),
        ("vitality", 14),
        ("comms", 14),
        ("media", 12),
    ]
    canonical_required = {
        "inbox": "inbox.unified_triage_queue",
        "execution": "execution.clingo_cycle_planner",
        "notes": "notes.daily_journal",
        "finance": "finance.double_entry_ledger",
        "knowledge": "knowledge.spaced_repetition",
    }
    for pack, count in pack_plan:
        for idx in range(count):
            if idx == 0 and pack in canonical_required:
                pid = canonical_required[pack]
            elif idx == 1 and pack == "knowledge":
                pid = "knowledge.chora_graph_explorer"
            else:
                pid = f"{pack}.plugin_{idx}"
            plugins.append({
                "plugin_number": num,
                "id": pid,
                "pack": pack,
                "runtime": {"type": "SANDBOXED"},
                "custody": {"default_tier": "internal_eng"},
            })
            num += 1
    (modulo / "closed-world-registry-200.json").write_text(json.dumps({"plugins": plugins}), encoding="utf-8")

    # Minimal Techne sovereign-ops-life.config.toml
    techne = tmp_path / "Techne" / "examples"
    techne.mkdir(parents=True)
    plugin_list = (
        '["inbox.cross_domain"]'
        if bad_plugin_id
        else (
            '["inbox.unified_triage_queue", "execution.clingo_cycle_planner", '
            '"notes.daily_journal", "finance.double_entry_ledger", '
            '"knowledge.spaced_repetition", "knowledge.chora_graph_explorer"]'
        )
    )
    (techne / "sovereign-ops-life.config.toml").write_text(
        f"[modulo_life_os]\nenable_plugins = {plugin_list}\n",
        encoding="utf-8",
    )

    # Minimal Praxis stdlib-only unit
    praxis = tmp_path / "Praxis" / "src" / "praxis"
    praxis.mkdir(parents=True)
    (praxis / "__init__.py").write_text("import json\nimport pathlib\n", encoding="utf-8")

    # Minimal Chora pure C++ core unit
    chora = tmp_path / "Chora" / "src" / "core"
    chora.mkdir(parents=True)
    (chora / "fixed.cpp").write_text("#include <cstdint>\n", encoding="utf-8")

    # Oikos host manifest
    manifest = tmp_path / "oikos.host_manifest-v1.json"
    manifest.write_text(
        json.dumps({
            "schema": "aristoteles.oikos.host_manifest-v1",
            "host_profile": "oikos_compact_16gb_noswap",
            "physical_ram_mib": 16384,
            "min_kernel_headroom_mib": 1024,
            "swap_enabled": swap_enabled,
            "neo4j_enabled": False,
            "cgroup_slices": {
                "oikos-core.slice": {"memory_low_mib": 1024, "memory_max_mib": 1536},
                "modulo-plane.slice": {"memory_low_mib": 2560, "memory_max_mib": 3584},
                "praxis-cells.slice": {"memory_max_mib": 5120, "max_active_worktrees": 4},
                "oikos-solvers.slice": {"memory_max_mib": 5120, "max_concurrent_holders": 1},
            },
        }),
        encoding="utf-8",
    )
    return tmp_path, manifest


def test_check_arch_all_repos_clean_and_cli(tmp_path: Path) -> None:
    root, manifest = _seed_minimal_workspace(tmp_path)
    verdict = check_arch_all_repos(manifest, workspace_root=root, use_aot=False)
    assert verdict["status"] == "CLEAN"
    assert verdict["violations"] == []

    rc = cli.main(["check-arch", "--all-repos", "--manifest", str(manifest), "--workspace-root", str(root), "--no-aot"])
    assert rc == 0


def test_check_arch_all_repos_catches_stale_plugin_id_and_swap(tmp_path: Path) -> None:
    root, manifest = _seed_minimal_workspace(tmp_path, bad_plugin_id=True, swap_enabled=True)
    verdict = check_arch_all_repos(manifest, workspace_root=root, use_aot=False)
    assert verdict["status"] == "VIOLATION"
    rules = {v["rule_id"] for v in verdict["violations"]}
    assert "TECHNE-SEAM-001" in rules
    assert "OIKOS-MANIFEST-002" in rules
