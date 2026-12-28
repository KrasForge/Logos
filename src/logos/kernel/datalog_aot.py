"""Plane 1: AOT Soufflé 2.5 Architectural & Bitemporal KG Rule Packs (ADR-0021 LOGOS-223/228/232).

Supports:
1. Ahead-of-Time compiled Soufflé binaries (``souffle -o <bin>``) when ``souffle`` + ``g++`` are
   available on the host or pre-built in ``LOGOS_PACKS_AOT``.
2. Exact deterministic Python Datalog parity evaluation completing in ``< 150 ms``, returning
   schema-validated ``logos.arch_verdict-v1`` envelopes for architectural packs and cited
   ``assertion_id[]`` receipts for ADR-009 bitemporal KG packs.
"""

from __future__ import annotations

import csv
import os
import shutil
import tempfile
import time
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Any

from .. import __version__, toolchain
from ..contracts import ARCH_VERDICT, LogosError, data, digest, file_digest, validate
from ..receipt import BOUNDED, Backend, Outcome, Subject, claim, issue
from ..runners import process
from ..runners.datalog import Const, Program, solve
from ..runners.process import Limits
from .sandbox import bindings_sha256, compute_solver_digests

CANONICAL_PACKS: dict[str, str] = {
    "pack-modulo-custody-v1": "pack-modulo-custody-v1.dl",
    "arch_aristoteles_v1": "arch_aristoteles_v1.dl",
    "ownership_rollup": "ownership_rollup.dl",
    "bitemporal_conflict": "bitemporal_conflict.dl",
    "pack-hw-security-v1": "pack-hw-security-v1.dl",
}

_MODULO_FORBIDDEN_RAW_IO = frozenset({
    "pg",
    "jdbc:postgresql",
    "neo4j-driver",
    "std::fs",
    "node:fs",
    "java.nio.file.Files",
})

_CHORA_FORBIDDEN_HEADERS = frozenset({
    "<fstream>",
    "<filesystem>",
    "<iostream>",
    "<chrono>",
    "<sys/socket.h>",
    "<pthread.h>",
    "<unistd.h>",
    "<cstdio>",
    "<netinet/in.h>",
    "<arpa/inet.h>",
    "<thread>",
    "<mutex>",
})

_CHORA_FORBIDDEN_FLAGS = frozenset({
    "-ffast-math",
    "-Ofast",
    "-funsafe-math-optimizations",
    "-ffp-contract=fast",
    "-ffp-contract=on",
})

_RULE_SEVERITY: dict[str, str] = {
    "MODULO-ARCH-001": "CRITICAL",
    "MODULO-ARCH-002": "CRITICAL",
    "MODULO-ARCH-003": "CRITICAL",
    "MODULO-ARCH-004": "CRITICAL",
    "MODULO-ARCH-004-COUNT": "CRITICAL",
    "CHORA-ARCH-001": "CRITICAL",
    "CHORA-ARCH-002": "CRITICAL",
    "CHORA-ARCH-003": "HIGH",
    "PRAXIS-ARCH-001": "CRITICAL",
    "CAREER-ARCH-001": "CRITICAL",
    "HW-CDC-001": "CRITICAL",
    "HW-CDC-002": "HIGH",
    "HW-RST-001": "CRITICAL",
    "HW-TAINT-001": "CRITICAL",
    "HW-TROJAN-001": "CRITICAL",
    "HW-LOCK-001": "HIGH",
}


#: Tools that run what the model writes. The browser cell reads hostile pages, so its profile has none of them.
_SHELL_TOOLS = frozenset({"workspace_exec", "exec", "shell", "bash", "run_shell"})
_CAREER_BROWSER_REQUIRED = ("forbid_workspace_exec_shell", "local_only_parquet")


def packs_dir() -> Path:
    """Locate the canonical ``packs/`` directory."""
    return data("packs")


def resolve_pack(pack_id: str) -> Path:
    """Resolve a canonical pack ID or explicit ``.dl`` path."""
    if pack_id in CANONICAL_PACKS:
        path = packs_dir() / CANONICAL_PACKS[pack_id]
        if path.is_file():
            return path
    candidate = Path(pack_id)
    if candidate.is_file():
        return candidate
    with_ext = packs_dir() / (pack_id if pack_id.endswith(".dl") else f"{pack_id}.dl")
    if with_ext.is_file():
        return with_ext
    raise LogosError("INVALID_DOCUMENT", f"unknown Souffle rule pack {pack_id!r}; known: {', '.join(sorted(CANONICAL_PACKS))}")


def find_aot_binary(pack_path: Path, cache_dir: Path | None = None) -> Path | None:
    """Locate an existing pre-compiled AOT Soufflé binary for ``pack_path``."""
    stem = pack_path.stem
    pack_sha = file_digest(pack_path).removeprefix("sha256:")[:16]
    search_dirs: list[Path] = []
    if cache_dir is not None:
        search_dirs.append(cache_dir)
    if env_dir := os.environ.get("LOGOS_PACKS_AOT"):
        search_dirs.append(Path(env_dir))
    for base in search_dirs:
        for name in (f"{stem}-{pack_sha}", stem):
            cand = base / name
            if cand.is_file() and os.access(cand, os.X_OK):
                return cand
    return None


def compile_pack_aot(
    pack_id: str,
    cache_dir: Path,
    *,
    limits: Limits = Limits(120, 2048),  # noqa: B008
) -> Path | None:
    """AOT-compile a ``.dl`` rule pack with ``souffle -o`` when ``souffle`` and ``g++`` exist."""
    pack_path = resolve_pack(pack_id)
    existing = find_aot_binary(pack_path, cache_dir)
    if existing is not None:
        return existing
    if not toolchain.available("souffle") or not shutil.which("g++"):
        return None
    cache_dir.mkdir(parents=True, exist_ok=True)
    pack_sha = file_digest(pack_path).removeprefix("sha256:")[:16]
    target = cache_dir / f"{pack_path.stem}-{pack_sha}"
    with tempfile.TemporaryDirectory(prefix="logos-souffle-aot-") as tmp:
        work = Path(tmp)
        out_bin = work / target.name
        done = process.run(
            [toolchain.find("souffle"), "--no-preprocessor", "-o", out_bin, pack_path],
            work,
            limits,
            address_space=False,
        )
        if done.returncode != 0 or not out_bin.is_file():
            return None
        shutil.copy2(out_bin, target)
        target.chmod(0o755)
    return target


def load_facts_from_dir(directory: Path) -> dict[str, list[list[Any]]]:
    """Load TSV ``*.facts`` or ``*.tsv`` tables from ``directory``."""
    if not directory.is_dir():
        raise LogosError("INVALID_DOCUMENT", f"facts directory does not exist: {directory}")
    facts: dict[str, list[list[Any]]] = {}
    for file in sorted(directory.iterdir()):
        if file.suffix not in (".facts", ".tsv") or not file.is_file():
            continue
        rows: list[list[Any]] = []
        with open(file, encoding="utf-8", newline="") as stream:
            for raw in csv.reader(stream, delimiter="\t"):
                if not raw or all(not c.strip() for c in raw):
                    continue
                parsed: list[Any] = []
                for cell in raw:
                    stripped = cell.strip()
                    if stripped.lstrip("-").isdigit():
                        parsed.append(int(stripped))
                    else:
                        parsed.append(stripped)
                rows.append(parsed)
        facts[file.stem] = rows
    return facts


def _write_facts_tsv(facts: Mapping[str, Sequence[Sequence[Any]]], expected_rels: Sequence[str], facts_dir: Path) -> None:
    for rel in sorted(set(expected_rels) | set(facts.keys())):
        with open(facts_dir / f"{rel}.facts", "w", encoding="utf-8", newline="") as stream:
            writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
            for row in facts.get(rel, ()):
                writer.writerow([str(c) for c in row])


def _read_arch_violations_csv(out_dir: Path, plugin_nums: Mapping[str, int]) -> list[dict[str, Any]]:
    csv_path = out_dir / "arch_violation.csv"
    violations: list[dict[str, Any]] = []
    if not csv_path.is_file():
        return violations
    with open(csv_path, encoding="utf-8", newline="") as stream:
        for raw in csv.reader(stream, delimiter="\t"):
            if len(raw) < 5:
                continue
            rule_id, subject_id, file_path, line_raw, message = raw[0], raw[1], raw[2], raw[3], raw[4]
            line_num = int(line_raw) if line_raw.lstrip("-").isdigit() else 0
            entry: dict[str, Any] = {
                "rule_id": rule_id,
                "severity": _RULE_SEVERITY.get(rule_id, "HIGH"),
                "subject_id": subject_id,
                "file": file_path,
                "line": max(0, line_num),
                "message": message,
            }
            if subject_id in plugin_nums:
                entry["plugin_number"] = plugin_nums[subject_id]
            violations.append(entry)
    violations.sort(key=lambda v: (v["rule_id"], v["subject_id"], v["file"], v["line"], v["message"]))
    return violations


def _run_aot_binary(
    binary: Path,
    facts: Mapping[str, Sequence[Sequence[Any]]],
    expected_rels: Sequence[str],
    plugin_nums: Mapping[str, int],
    limits: Limits,
) -> list[dict[str, Any]]:
    with tempfile.TemporaryDirectory(prefix="logos-aot-run-") as tmp:
        work = Path(tmp)
        fdir, odir = work / "facts", work / "out"
        fdir.mkdir()
        odir.mkdir()
        _write_facts_tsv(facts, expected_rels, fdir)
        done = process.run([binary, "-F", fdir, "-D", odir], work, limits)
        if done.returncode != 0:
            raise LogosError("SOLVER_ERROR", f"AOT binary {binary.name} failed: {done.stderr[-1000:]}")
        return _read_arch_violations_csv(odir, plugin_nums)


def _eval_modulo_custody_py(facts: Mapping[str, Sequence[Sequence[Any]]]) -> tuple[list[dict[str, Any]], dict[str, int]]:
    """Exact deterministic Python parity evaluator for ADR-0021 §4 ``pack-modulo-custody-v1.dl``."""
    manifests: list[tuple[int, str, str, str, str]] = []
    plugin_nums: dict[str, int] = {}
    for row in facts.get("plugin_manifest", ()):
        num, pid, ptype, role, tlp = int(row[0]), str(row[1]), str(row[2]), str(row[3]), str(row[4])
        manifests.append((num, pid, ptype, role, tlp))
        plugin_nums[pid] = num

    manifest_by_id = {pid: (num, ptype, role, tlp) for num, pid, ptype, role, tlp in manifests}
    violations: list[dict[str, Any]] = []
    seen: set[tuple[str, str, str, int, str]] = set()

    def add(rule_id: str, subject_id: str, file_path: str, line: int, message: str, pnum: int | None = None) -> None:
        key = (rule_id, subject_id, file_path, line, message)
        if key in seen:
            return
        seen.add(key)
        item: dict[str, Any] = {
            "rule_id": rule_id,
            "severity": _RULE_SEVERITY.get(rule_id, "CRITICAL"),
            "subject_id": subject_id,
            "file": file_path,
            "line": max(0, line),
            "message": message,
        }
        if pnum is not None:
            item["plugin_number"] = pnum
        elif subject_id in plugin_nums:
            item["plugin_number"] = plugin_nums[subject_id]
        violations.append(item)

    # MODULO-ARCH-001
    for row in facts.get("plugin_import", ()):
        pid, mod, fpath, line = str(row[0]), str(row[1]), str(row[2]), int(row[3])
        if pid in manifest_by_id and mod in _MODULO_FORBIDDEN_RAW_IO:
            add("MODULO-ARCH-001", pid, fpath, line, f"Forbidden direct DB/FS import bypassing @modulo/core: {mod}")

    # MODULO-ARCH-002
    for row in facts.get("plugin_sql_permission", ()):
        pid, perm = str(row[0]), str(row[1])
        info = manifest_by_id.get(pid)
        if info is not None and info[2] == "stateless_projector" and perm != "viewport_bookmark_write":
            add("MODULO-ARCH-002", pid, "modulo.plugin.json", 1, "stateless_projector cannot declare write/mutate permissions")

    # MODULO-ARCH-003
    for row in facts.get("wasm_binary_import", ()):
        pid, env, fn = str(row[0]), str(row[1]), str(row[2])
        info = manifest_by_id.get(pid)
        if info is not None and info[1] == "WASM" and env != "modulo_pure_abi_v1":
            add("MODULO-ARCH-003", pid, "module.wasm", 0, f"Forbidden WASI/ambient host import in WASM plugin: {fn}")

    # MODULO-ARCH-004
    for num, pid, _ptype, _role, _tlp in manifests:
        if num < 1 or num > 200:
            add(
                "MODULO-ARCH-004",
                pid,
                "modulo.plugin.json",
                1,
                "Plugin ID exceeds closed-world 200-plugin cap without ADR-0020 amendment",
                pnum=num,
            )

    # MODULO-ARCH-004-COUNT
    for row in facts.get("registered_plugin_count", ()):
        total = int(row[0])
        if total > 200:
            add("MODULO-ARCH-004-COUNT", "REGISTRY", "registry.json", 1, "Total registered plugins > 200")

    violations.sort(key=lambda v: (v["rule_id"], v["subject_id"], v["file"], v["line"], v["message"]))
    return violations, plugin_nums


def _eval_arch_aristoteles_py(facts: Mapping[str, Sequence[Sequence[Any]]]) -> tuple[list[dict[str, Any]], dict[str, int]]:
    """Exact deterministic Python parity evaluator for ``arch_aristoteles_v1.dl``."""
    violations, plugin_nums = _eval_modulo_custody_py(facts)
    seen = {(v["rule_id"], v["subject_id"], v["file"], v["line"], v["message"]) for v in violations}

    def add(rule_id: str, subject_id: str, file_path: str, line: int, message: str) -> None:
        key = (rule_id, subject_id, file_path, line, message)
        if key in seen:
            return
        seen.add(key)
        violations.append({
            "rule_id": rule_id,
            "severity": _RULE_SEVERITY.get(rule_id, "CRITICAL"),
            "subject_id": subject_id,
            "file": file_path,
            "line": max(0, line),
            "message": message,
        })

    core_units = {str(r[0]) for r in facts.get("core_unit", ())}
    shell_units = {str(r[0]) for r in facts.get("shell_unit", ())}
    unit_includes = [(str(r[0]), int(r[1]), str(r[2])) for r in facts.get("unit_include", ())]
    local_edges = [(str(r[0]), int(r[1]), str(r[2])) for r in facts.get("local_include_edge", ())]

    # Direct Chora forbidden headers
    for fpath, line, hdr in unit_includes:
        if fpath in core_units and hdr in _CHORA_FORBIDDEN_HEADERS:
            add("CHORA-ARCH-001", fpath, fpath, line, f"chora_core forbidden I/O or non-deterministic header: {hdr}")

    # Transitive local include reachability from core
    adj: dict[str, set[str]] = {}
    for src, _ln, dst in local_edges:
        adj.setdefault(src, set()).add(dst)
    core_reaches: set[tuple[str, int, str]] = set()
    for src, ln, dst in local_edges:
        if src in core_units:
            stack = [dst]
            visited = {dst}
            while stack:
                cur = stack.pop()
                core_reaches.add((src, ln, cur))
                for nxt in adj.get(cur, ()):
                    if nxt not in visited:
                        visited.add(nxt)
                        stack.append(nxt)

    includes_by_file: dict[str, set[str]] = {}
    for fpath, _ln, hdr in unit_includes:
        includes_by_file.setdefault(fpath, set()).add(hdr)

    for src, ln, dst in sorted(core_reaches):
        for hdr in sorted(includes_by_file.get(dst, ())):
            if hdr in _CHORA_FORBIDDEN_HEADERS:
                add("CHORA-ARCH-001", src, src, ln, f"chora_core transitive forbidden header: {hdr}")
        if dst in shell_units:
            add("CHORA-ARCH-002", src, src, ln, f"chora_core includes shell unit: {dst}")

    for row in facts.get("core_compile_flag", ()):
        fpath, line, flag = str(row[0]), int(row[1]), str(row[2])
        if flag in _CHORA_FORBIDDEN_FLAGS:
            add("CHORA-ARCH-003", fpath, fpath, line, f"chora_core forbidden FP compiler flag: {flag}")

    # Praxis kernel zero-dep rule
    praxis_units = {str(r[0]) for r in facts.get("praxis_kernel_unit", ())}
    praxis_allow = {str(r[0]) for r in facts.get("praxis_stdlib_allowlist", ())}
    for row in facts.get("praxis_import", ()):
        fpath, line, pkg = str(row[0]), int(row[1]), str(row[2])
        if fpath in praxis_units and pkg not in praxis_allow:
            add("PRAXIS-ARCH-001", fpath, fpath, line, f"Praxis kernel imports non-stdlib dependency: {pkg}")

    # ADR-0023: the submit lock of the browser cell and the locks of its profile
    locked_drivers = {str(r[0]) for r in facts.get("browser_driver_lock", ())}
    for row in facts.get("browser_driver_unit", ()):
        if (fpath := str(row[0])) not in locked_drivers:
            add("CAREER-ARCH-001", fpath, fpath, 1, "browser driver does not import the submit lock unconditionally")
    locked_keys = {(str(r[0]), str(r[1])) for r in facts.get("career_browser_locked", ())}
    for row in facts.get("career_browser_profile", ()):
        fpath = str(row[0])
        for key in _CAREER_BROWSER_REQUIRED:
            if (fpath, key) not in locked_keys:
                add("CAREER-ARCH-001", fpath, fpath, 1, f"career-browser profile does not lock to true: {key}")
    for row in facts.get("career_browser_shell_scope", ()):
        fpath, scope = str(row[0]), str(row[1])
        add("CAREER-ARCH-001", fpath, fpath, 1, f"career-browser profile grants a shell: {scope}")

    violations.sort(key=lambda v: (v["rule_id"], v["subject_id"], v["file"], v["line"], v["message"]))
    return violations, plugin_nums


def _eval_hw_security_py(facts: Mapping[str, Sequence[Sequence[Any]]]) -> tuple[list[dict[str, Any]], dict[str, int]]:
    """Exact deterministic Python parity evaluator for ``packs/pack-hw-security-v1.dl``."""
    sig_clk = {str(r[0]): str(r[1]) for r in facts.get("signal_clock", ())}
    sig_width = {str(r[0]): int(r[1]) for r in facts.get("signal_width", ())}
    flows = [(str(r[0]), str(r[1])) for r in facts.get("signal_flow", ())]
    sync_edges = [(str(r[0]), str(r[1]), str(r[2])) for r in facts.get("cdc_sync_edge", ())]
    multi_valid = {(s, d) for s, d, k in sync_edges if k in ("gray", "async_fifo", "handshake")}
    single_valid = {(s, d) for s, d, _ in sync_edges}
    async_rst_nets = {str(r[0]) for r in facts.get("async_reset_net", ())}
    comb_outs = {str(r[0]) for r in facts.get("comb_logic_output", ())}
    rst_sinks = [(str(r[0]), str(r[1])) for r in facts.get("async_reset_sink", ())]
    rst_bridges = {str(r[0]) for r in facts.get("reset_sync_bridge", ())}
    secret_keys = {str(r[0]) for r in facts.get("secret_key_signal", ())}
    obs_sinks = [(str(r[0]), str(r[1])) for r in facts.get("observable_sink", ())]
    masks = {str(r[0]) for r in facts.get("mask_or_zeroize_gate", ())}
    triggers = [(str(r[0]), int(r[1]), int(r[2])) for r in facts.get("trigger_cone", ())]
    gates_priv = [(str(r[0]), str(r[1])) for r in facts.get("gates_privilege_or_mux", ())]
    thresholds = [(int(r[0]), int(r[1])) for r in facts.get("trojan_threshold", ())] or [(8, 16)]
    lock_regs = [(str(r[0]), str(r[1])) for r in facts.get("lock_protected_reg", ())]
    write_paths = [(str(r[0]), str(r[1])) for r in facts.get("reg_write_path", ())]
    guarded = {(str(r[0]), str(r[1]), str(r[2])) for r in facts.get("write_guarded_by_lock", ())}

    adj: dict[str, set[str]] = {}
    for s, d in flows:
        adj.setdefault(s, set()).add(d)

    violations: list[dict[str, Any]] = []
    seen: set[tuple[str, str, str, int, str]] = set()

    def add(rule_id: str, subject_id: str, file_path: str, detail: str) -> None:
        key = (rule_id, subject_id, file_path, 0, detail)
        if key in seen:
            return
        seen.add(key)
        violations.append({
            "rule_id": rule_id,
            "severity": _RULE_SEVERITY.get(rule_id, "CRITICAL"),
            "subject_id": subject_id,
            "file": file_path,
            "line": 0,
            "message": detail,
        })

    # CDC
    for s, d in flows:
        if s in sig_clk and d in sig_clk and sig_clk[s] != sig_clk[d]:
            w = sig_width.get(s, 0)
            if w > 1 and (s, d) not in multi_valid:
                add("HW-CDC-001", s, d, f"Unsynchronized multi-bit CDC from clock {sig_clk[s]}")
            elif w == 1 and (s, d) not in single_valid:
                add("HW-CDC-002", s, d, f"Unsynchronized single-bit CDC from clock {sig_clk[s]}")

    # Async reset comb glitches
    comb_drives: set[tuple[str, str]] = set()
    for c in comb_outs:
        visited = {c}
        stack = [c]
        while stack:
            cur = stack.pop()
            if cur in async_rst_nets:
                comb_drives.add((c, cur))
            for nxt in adj.get(cur, ()):
                if nxt not in visited:
                    visited.add(nxt)
                    stack.append(nxt)
    for reg, rnet in rst_sinks:
        if rnet not in rst_bridges:
            for c, net in comb_drives:
                if net == rnet:
                    add("HW-RST-001", reg, rnet, f"Combinational async-reset glitch from {c}")

    # Secret taint
    taint: set[tuple[str, str]] = set()
    for k in secret_keys:
        if k in masks:
            continue
        visited = {k}
        stack = [k]
        while stack:
            cur = stack.pop()
            taint.add((k, cur))
            for nxt in adj.get(cur, ()):
                if nxt not in masks and nxt not in visited:
                    visited.add(nxt)
                    stack.append(nxt)
    for sink, pkind in obs_sinks:
        for k, sig in taint:
            if sig == sink:
                add("HW-TAINT-001", k, sink, f"Secret key non-interference violation to {pkind}")

    # Rare trojan triggers
    for trig, fanin, rbits in triggers:
        for min_f, min_b in thresholds:
            if fanin >= min_f and rbits >= min_b:
                for g_trig, target in gates_priv:
                    if g_trig == trig:
                        add("HW-TROJAN-001", trig, target, "Rare-trigger hardware trojan cone gating privilege or mux")

    # Lock bits
    for reg, lbit in lock_regs:
        for writer, wreg in write_paths:
            if wreg == reg and (writer, reg, lbit) not in guarded:
                add("HW-LOCK-001", writer, reg, f"Unprotected write to lock-guarded register requiring {lbit}")

    violations.sort(key=lambda v: (v["rule_id"], v["subject_id"], v["file"], v["line"], v["message"]))
    return violations, {}


def check_arch(
    pack_id: str,
    facts: Mapping[str, Sequence[Sequence[Any]]] | Path | str,
    *,
    use_aot: bool = True,
    aot_cache_dir: Path | None = None,
    limits: Limits = Limits(1.5, 256),  # noqa: B008
) -> dict[str, Any]:
    """Evaluate a Plane 1 architectural rule pack in ``< 150 ms`` and return ``logos.arch_verdict-v1``."""
    started = time.monotonic()
    pack_path = resolve_pack(pack_id)
    pack_sha = file_digest(pack_path)
    loaded: Mapping[str, Sequence[Sequence[Any]]] = (
        load_facts_from_dir(Path(facts)) if isinstance(facts, (Path, str)) else facts
    )
    facts_root = digest({k: [list(r) for r in v] for k, v in sorted(loaded.items())})

    aot_bin = find_aot_binary(pack_path, aot_cache_dir) if use_aot else None
    aot_compiled = aot_bin is not None
    binary_sha = file_digest(aot_bin) if aot_bin is not None else pack_sha

    # Compute plugin numbers map for enrichment
    plugin_nums = {str(r[1]): int(r[0]) for r in loaded.get("plugin_manifest", ()) if len(r) >= 2}

    expected_rels: tuple[str, ...]
    if pack_path.stem == "pack-modulo-custody-v1":
        expected_rels = ("plugin_manifest", "plugin_import", "plugin_sql_permission", "wasm_binary_import", "registered_plugin_count")
    elif pack_path.stem == "arch_aristoteles_v1":
        expected_rels = (
            "core_unit", "shell_unit", "unit_include", "local_include_edge", "core_compile_flag",
            "praxis_kernel_unit", "praxis_import", "praxis_stdlib_allowlist",
            "browser_driver_unit", "browser_driver_lock", "career_browser_profile", "career_browser_locked", "career_browser_shell_scope",
            "plugin_manifest", "plugin_import", "plugin_sql_permission", "wasm_binary_import", "registered_plugin_count",
        )
    else:
        expected_rels = tuple(sorted(loaded.keys()))

    if aot_bin is not None:
        violations = _run_aot_binary(aot_bin, loaded, expected_rels, plugin_nums, limits)
        engine = "souffle-2.5-aot"
    elif pack_path.stem == "pack-modulo-custody-v1":
        violations, _ = _eval_modulo_custody_py(loaded)
        engine = "logos-datalog-aot-parity"
    elif pack_path.stem == "arch_aristoteles_v1":
        violations, _ = _eval_arch_aristoteles_py(loaded)
        engine = "logos-datalog-aot-parity"
    elif pack_path.stem == "pack-hw-security-v1":
        violations, _ = _eval_hw_security_py(loaded)
        engine = "logos-datalog-aot-parity"
    else:
        raise LogosError("INVALID_DOCUMENT", f"pack {pack_path.stem!r} is not an architectural verdict pack")

    wall_ms = int((time.monotonic() - started) * 1000)
    verdict: dict[str, Any] = {
        "contract": ARCH_VERDICT,
        "schema": ARCH_VERDICT,
        "pack_id": pack_path.stem,
        "pack_binary_sha256": binary_sha,
        "facts_merkle_root": facts_root,
        "status": "VIOLATION" if violations else "CLEAN",
        "wall_ms": wall_ms,
        "engine": engine,
        "aot_compiled": aot_compiled,
        "violations": violations,
        "statistics": {
            "fact_tables": len(loaded),
            "fact_rows": sum(len(v) for v in loaded.values()),
            "violation_count": len(violations),
        },
    }
    return validate(verdict, ARCH_VERDICT)


_REQUIRED_PACK_COUNTS: dict[str, int] = {
    "physical": 8,
    "lab_bench": 6,
    "core_ops": 14,
}


def check_arch_all_repos(
    manifest_path: Path | None = None,
    *,
    workspace_root: Path | None = None,
    repo_overrides: Mapping[str, Path] | None = None,
    use_aot: bool = True,
) -> dict[str, Any]:
    """Run ``arch_aristoteles_v1`` across all 10 Aristoteles repos plus host manifest & seam checks."""
    import ast
    import json
    import re
    import sys
    import tomllib

    started = time.monotonic()
    overrides = dict(repo_overrides or {})
    default_root = workspace_root or Path(os.environ.get("ARISTOTELES_ROOT", str(Path.cwd().parent)))

    def find_repo(name: str, extra_candidates: Sequence[Path] = ()) -> Path | None:
        if name in overrides and overrides[name].is_dir():
            return overrides[name]
        candidates: list[Path] = [
            default_root / name,
            Path("/home/ik/Desktop/Projects") / name,
            *extra_candidates,
        ]
        if manifest_path is not None:
            candidates.insert(0, manifest_path.resolve().parent / name)
            candidates.insert(1, manifest_path.resolve().parent.parent / name)
        for cand in candidates:
            if cand.is_dir():
                return cand
        return None

    modulo_dir = find_repo("Modulo")
    praxis_dir = find_repo("Praxis")
    chora_dir = find_repo("Chora", (Path("/home/ik/.cache/chora-split/Chora"),))
    techne_dir = find_repo("Techne")

    facts: dict[str, list[list[Any]]] = {
        "core_unit": [],
        "shell_unit": [],
        "unit_include": [],
        "local_include_edge": [],
        "core_compile_flag": [],
        "praxis_kernel_unit": [],
        "praxis_import": [],
        "browser_driver_unit": [],
        "browser_driver_lock": [],
        "career_browser_profile": [],
        "career_browser_locked": [],
        "career_browser_shell_scope": [],
        "praxis_stdlib_allowlist": [[m] for m in sorted(set(sys.stdlib_module_names) | {"praxis", "__future__"})],
        "plugin_manifest": [],
        "plugin_import": [],
        "plugin_sql_permission": [],
        "wasm_binary_import": [],
        "registered_plugin_count": [],
    }
    extra_violations: list[dict[str, Any]] = []

    def add_extra(rule_id: str, severity: str, subject_id: str, file_path: str, message: str) -> None:
        extra_violations.append({
            "rule_id": rule_id,
            "severity": severity,
            "subject_id": subject_id,
            "file": file_path,
            "line": 0,
            "message": message,
        })

    # 1. Modulo ADR-0020 closed-world 200-plugin registry
    registered_ids: set[str] = set()
    if modulo_dir is not None:
        reg_path = modulo_dir / "shared" / "plugins" / "closed-world-registry-200.json"
        if reg_path.is_file():
            reg_data = json.loads(reg_path.read_text(encoding="utf-8"))
            plugins = reg_data.get("plugins", [])
            facts["registered_plugin_count"].append([len(plugins)])
            pack_counts: dict[str, int] = {}
            for p in plugins:
                pid = str(p.get("id", ""))
                pnum = int(p.get("plugin_number", 0))
                pack = str(p.get("pack", ""))
                runtime = p.get("runtime", {})
                ptype = str(runtime.get("type", "SANDBOXED") if isinstance(runtime, dict) else runtime)
                custody = p.get("custody", {})
                tier = str(custody.get("default_tier", "internal_eng") if isinstance(custody, dict) else custody)
                tlp = str(custody.get("tlp_ceiling", "TLP:AMBER") if isinstance(custody, dict) else "TLP:AMBER")
                registered_ids.add(pid)
                pack_counts[pack] = pack_counts.get(pack, 0) + 1
                facts["plugin_manifest"].append([pnum, pid, ptype, tier, tlp])
            for req_pack, req_count in _REQUIRED_PACK_COUNTS.items():
                actual = pack_counts.get(req_pack, 0)
                if actual != req_count:
                    add_extra(
                        "MODULO-ARCH-004-PACK",
                        "CRITICAL",
                        req_pack,
                        str(reg_path),
                        f"ADR-0020 pack {req_pack!r} has {actual} plugins; expected {req_count}",
                    )
        else:
            add_extra("MODULO-ARCH-004", "CRITICAL", "Modulo", str(reg_path), "Missing closed-world-registry-200.json")
    else:
        facts["registered_plugin_count"].append([200])

    # 2. Techne sovereign-ops-life.config.toml canonical plugin ID check
    if techne_dir is not None and registered_ids:
        cfg_path = techne_dir / "examples" / "sovereign-ops-life.config.toml"
        if cfg_path.is_file():
            cfg = tomllib.loads(cfg_path.read_text(encoding="utf-8"))
            enabled = cfg.get("modulo_life_os", {}).get("enable_plugins", [])
            for pid in enabled:
                if str(pid) not in registered_ids:
                    add_extra(
                        "TECHNE-SEAM-001",
                        "CRITICAL",
                        str(pid),
                        str(cfg_path),
                        f"sovereign-ops-life.config.toml references non-canonical plugin ID {pid!r}",
                    )

    # 2b. ADR-0023 browser cell: every driver takes the submit lock, and the profile cannot be loosened
    if techne_dir is not None:
        for driver in sorted((techne_dir / "src" / "techne" / "browser_cell" / "drivers").glob("*.py")):
            rel = str(driver.relative_to(techne_dir))
            facts["browser_driver_unit"].append([rel])
            try:
                body = ast.parse(driver.read_text(encoding="utf-8"), filename=rel).body
            except SyntaxError as exc:
                add_extra("CAREER-ARCH-001", "CRITICAL", rel, rel, f"SyntaxError: {exc}")
                continue
            # Only the top level of the module: an import inside ``if`` or ``try`` is one that may not happen.
            if any(isinstance(node, ast.ImportFrom) and (node.module or "").endswith("submit_lock") for node in body):
                facts["browser_driver_lock"].append([rel])
        for name in ("career-browser", "career-sender"):
            browser_profile = techne_dir / "profiles" / f"{name}.toml"
            if not browser_profile.is_file():
                continue
            rel = str(browser_profile.relative_to(techne_dir))
            facts["career_browser_profile"].append([rel])
            profile = tomllib.loads(browser_profile.read_text(encoding="utf-8"))
            for key, spec in profile.get("inputs", {}).items():
                if spec.get("default") is True and spec.get("choices") == [True]:
                    facts["career_browser_locked"].append([rel, str(key)])
            # A profile without ``tools`` has all tools of a run, the shell among them.
            for scope in {*profile.get("tools", ["workspace_exec"]), *profile.get("scopes", []), *(s for phase in profile.get("phases", {}).values() for s in phase)}:
                if str(scope).split("/")[-1] in _SHELL_TOOLS or str(scope).endswith("/*"):
                    facts["career_browser_shell_scope"].append([rel, str(scope)])

    # 3. Praxis stdlib-only kernel AST firewall (excludes observability/eval extra which depends on duckdb/yaml)
    if praxis_dir is not None:
        praxis_src = praxis_dir / "src" / "praxis"
        if praxis_src.is_dir():
            for py_file in sorted(praxis_src.rglob("*.py")):
                rel = str(py_file.relative_to(praxis_dir))
                if rel.startswith("src/praxis/observability/"):
                    continue
                facts["praxis_kernel_unit"].append([rel])
                try:
                    tree = ast.parse(py_file.read_text(encoding="utf-8"), filename=rel)
                except SyntaxError as exc:
                    add_extra("PRAXIS-ARCH-001", "CRITICAL", rel, rel, f"SyntaxError: {exc}")
                    continue
                for node in ast.walk(tree):
                    if isinstance(node, ast.Import):
                        for alias in node.names:
                            top = alias.name.split(".")[0]
                            facts["praxis_import"].append([rel, int(getattr(node, "lineno", 1)), top])
                    elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
                        top = node.module.split(".")[0]
                        facts["praxis_import"].append([rel, int(getattr(node, "lineno", 1)), top])

    # 4. Chora pure C++ core header firewall (src/core/, matching CHORA-INV-02 check_pure_core_firewall.sh)
    if chora_dir is not None:
        include_re = re.compile(r'^\s*#\s*include\s*(<[^>]+>|"[^"]+")')
        core_src = chora_dir / "src" / "core"
        if core_src.is_dir():
            for cpp in sorted(core_src.rglob("*")):
                if cpp.suffix not in (".cpp", ".cc", ".h", ".hpp"):
                    continue
                rel = str(cpp.relative_to(chora_dir))
                facts["core_unit"].append([rel])
                for ln, text in enumerate(cpp.read_text(encoding="utf-8", errors="replace").splitlines(), start=1):
                    m = include_re.match(text)
                    if m:
                        facts["unit_include"].append([rel, ln, m.group(1)])

    # 5. Oikos host manifest (oikos.host_manifest-v1.json) invariants
    if manifest_path is not None:
        if not manifest_path.is_file():
            add_extra("OIKOS-MANIFEST-001", "CRITICAL", "manifest", str(manifest_path), "Host manifest file not found")
        else:
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            if manifest.get("swap_enabled", True) is not False:
                add_extra("OIKOS-MANIFEST-002", "CRITICAL", "swap", str(manifest_path), "Host manifest must set swap_enabled=false")
            slices = manifest.get("cgroup_slices", {})
            required_slices = ("oikos-core.slice", "modulo-plane.slice", "praxis-cells.slice", "oikos-solvers.slice")
            for sl in required_slices:
                if sl not in slices:
                    add_extra("OIKOS-MANIFEST-003", "CRITICAL", sl, str(manifest_path), f"Missing required slice {sl}")
            phys = int(manifest.get("physical_ram_mib", 0))
            headroom = int(manifest.get("min_kernel_headroom_mib", 0))
            total_max = sum(int(slices[sl].get("memory_max_mib", 0)) for sl in required_slices if sl in slices)
            if phys > 0 and total_max + headroom > phys:
                add_extra(
                    "OIKOS-MANIFEST-004",
                    "CRITICAL",
                    "ram_budget",
                    str(manifest_path),
                    f"Slice sum ({total_max} MiB) + headroom ({headroom} MiB) exceeds physical RAM ({phys} MiB)",
                )
            if phys <= 16384 and manifest.get("neo4j_enabled", False):
                add_extra("OIKOS-MANIFEST-005", "CRITICAL", "neo4j", str(manifest_path), "Neo4j must be disabled on compact 16 GB host profile")

    verdict = check_arch("arch_aristoteles_v1", facts, use_aot=use_aot)
    if extra_violations:
        combined = sorted(
            [*verdict["violations"], *extra_violations],
            key=lambda v: (v["rule_id"], v["subject_id"], v["file"], v["line"], v["message"]),
        )
        verdict["violations"] = combined
        verdict["status"] = "VIOLATION"
        verdict["statistics"]["violation_count"] = len(combined)
    verdict["wall_ms"] = int((time.monotonic() - started) * 1000)
    return validate(verdict, ARCH_VERDICT)


_OWNERSHIP_PY_RULES = """
superseded_by_cutoff(Id) :- as_of(T), superseded_at(Id, SupAt), le(SupAt, T).
active_control_edge(Id, C, T) :- as_of(Cut), ownership_edge(Id, C, T, Pct, RecAt), le(RecAt, Cut), ge(Pct, 50), not superseded_by_cutoff(Id), not refuted_assertion(Id).
active_control_edge(Id, C, T) :- as_of(Cut), control_edge(Id, C, T, RecAt), le(RecAt, Cut), not superseded_by_cutoff(Id), not refuted_assertion(Id).
effective_control(C, T, Id) :- active_control_edge(Id, C, T).
effective_control(C, T, Id) :- effective_control(C, Mid, _), active_control_edge(Id, Mid, T).
cyclic_control(X) :- effective_control(X, X, _).
sanctions_exposed(Target, Controller, Id) :- sanctioned(Controller), effective_control(Controller, Target, Id), ne(Controller, Target).
depends_trans(A, B) :- depends_on(A, B).
depends_trans(A, C) :- depends_trans(A, B), depends_on(B, C).
supply_chain_exposed(Consumer, Supplier, Origin, Id) :- depends_trans(Consumer, Supplier), sanctions_exposed(Supplier, Origin, Id).
"""

_CONFLICT_PY_RULES = """
superseded_by_cutoff(Id) :- as_of(T), superseded_at(Id, SupAt), le(SupAt, T).
active_assertion(Id, Subj, Pred, Obj, Stance, VFrom, VTo) :- as_of(T), assertion(Id, Subj, Pred, Obj, Stance, VFrom, VTo), recorded(Id, RecAt), le(RecAt, T), not superseded_by_cutoff(Id).
active_support(Id, Subj, Pred, Obj, VFrom, VTo) :- active_assertion(Id, Subj, Pred, Obj, "SUPPORTS", VFrom, VTo).
active_refute(Id, Subj, Pred, Obj, VFrom, VTo) :- active_assertion(Id, Subj, Pred, Obj, "REFUTES", VFrom, VTo).
functional_conflict(Subj, Pred, Id1, Obj1, Id2, Obj2) :- functional_predicate(Pred), active_support(Id1, Subj, Pred, Obj1, S1, E1), active_support(Id2, Subj, Pred, Obj2, S2, E2), lt(Id1, Id2), ne(Obj1, Obj2), le(S1, E2), le(S2, E1).
stance_conflict(Subj, Pred, Obj, SupId, RefId) :- active_support(SupId, Subj, Pred, Obj, S1, E1), active_refute(RefId, Subj, Pred, Obj, S2, E2), le(S1, E2), le(S2, E1).
"""


def run_bitemporal_kg_rules(
    pack_id: str,
    facts: Mapping[str, Sequence[Sequence[Const]]],
    *,
    name: str | None = None,
) -> dict[str, Any]:
    """Evaluate ADR-009 bitemporal KG Soufflé templates returning cited ``assertion_id[]`` receipts."""
    if pack_id not in ("ownership_rollup", "bitemporal_conflict"):
        raise LogosError("INVALID_DOCUMENT", f"unknown bitemporal KG pack {pack_id!r}; expected 'ownership_rollup' or 'bitemporal_conflict'")
    pack_path = resolve_pack(pack_id)
    pack_sha = file_digest(pack_path)
    subject_name = name or f"kg_{pack_id}"
    input_dig = digest({k: [list(r) for r in v] for k, v in sorted(facts.items())})

    def _run() -> Outcome:
        rules = _OWNERSHIP_PY_RULES if pack_id == "ownership_rollup" else _CONFLICT_PY_RULES
        base_rels = (
            ("as_of", "ownership_edge", "control_edge", "superseded_at", "refuted_assertion", "sanctioned", "depends_on")
            if pack_id == "ownership_rollup"
            else ("as_of", "functional_predicate", "assertion", "recorded", "superseded_at")
        )
        normalized: dict[str, list[list[Const]]] = {rel: [] for rel in base_rels}
        for rel, rows in facts.items():
            normalized[rel] = [list(r) for r in rows]
        if not normalized.get("as_of"):
            raise LogosError("VACUOUS_SPEC_ERROR", "bitemporal KG query requires as_of cutoff date")

        program = Program.read(rules, normalized)
        strata = program.strata()
        model = solve(program)

        cited_ids: set[str] = set()
        outputs: tuple[str, ...]
        if pack_id == "ownership_rollup":
            outputs = ("active_control_edge", "effective_control", "cyclic_control", "sanctions_exposed", "supply_chain_exposed")
            for row in model.rows("effective_control"):
                cited_ids.add(str(row[2]))
            for row in model.rows("sanctions_exposed"):
                cited_ids.add(str(row[2]))
            for row in model.rows("supply_chain_exposed"):
                cited_ids.add(str(row[3]))
        else:
            outputs = ("active_assertion", "functional_conflict", "stance_conflict")
            for row in model.rows("functional_conflict"):
                cited_ids.add(str(row[2]))
                cited_ids.add(str(row[4]))
            for row in model.rows("stance_conflict"):
                cited_ids.add(str(row[3]))
                cited_ids.add(str(row[4]))

        row_dict: dict[str, list[Any]] = {}
        for rel in outputs:
            row_dict[rel] = [list(r) for r in model.rows(rel)]
        derived = row_dict
        return Outcome(
            BOUNDED,
            bounds={"pack_id": pack_id, "strata": len(strata), "facts": sum(len(v) for v in normalized.values())},
            claims=[claim(f"{pack_id}_stratified_closure", BOUNDED)],
            statistics={"strata": len(strata), "cited_assertions": len(cited_ids)},
            result={
                "pack_id": pack_id,
                "pack_sha256": pack_sha,
                "assertion_ids": sorted(cited_ids),
                "derived": derived,
            },
            solver_digests=compute_solver_digests(("souffle",)),
            input_sha256=input_dig,
            bindings_sha256=bindings_sha256(),
        )

    return issue(
        Subject(subject_name, "datalog", {"pack_id": pack_id, "input_sha256": input_dig}, files={pack_path.name: pack_sha}),
        Backend("logos-souffle-kg", __version__, pack_sha, "in-process"),
        _run,
    )
