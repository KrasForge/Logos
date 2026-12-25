"""Stratified Soufflé 2.5 & Python Datalog evaluator for ADR-0020 200-plugin custody invariants.

Enforces all four architectural invariants over Modulo plugin manifests (``modulo.plugin.json``)
with live Soufflé 2.5 parity:
1. No direct ``pg``, ``neo4j-driver``, or ``std::fs`` import bypass (``SAB-LIFE-03`` / ADR-0013).
2. ``stateless_projector`` plugins declare zero SQL/entity write permissions.
3. ``WASM`` plugins enforce zero ambient authority (``wasm32-unknown-unknown``, bounded
   ``wasm_fuel_limit``, zero WASI network/filesystem imports, no outbound network).
4. Closure gate against Plugin ``#201`` (rejects any 201st or non-canonical plugin ID unless
   accompanied by an explicit ADR amendment flag + reference).
"""

from __future__ import annotations

import csv
import re
import tempfile
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Any

from .. import __version__, toolchain
from ..contracts import LogosError, file_digest
from ..counterexample import trace
from ..receipt import BOUNDED, REFUTED, UNKNOWN, Backend, Outcome, Subject, claim, issue, worst
from ..runners import process
from ..runners.datalog import Const, Program, Relations, Row, solve
from ..runners.process import Limits
from .registry import CANONICAL_PLUGIN_IDS, CANONICAL_PLUGINS

PACK_PATH = Path(__file__).with_name("pack-modulo-custody-v1.dl")
MAX_CANONICAL_PLUGINS = 200
DEFAULT_MAX_WASM_FUEL = 10_000_000

FORBIDDEN_DIRECT_IMPORTS: tuple[str, ...] = (
    "pg",
    "neo4j-driver",
    "std::fs",
    "psycopg",
    "psycopg2",
    "postgres",
    "tokio_postgres",
    "sqlx::postgres",
    "node:fs",
    "fs",
)

SQL_WRITE_PERMISSIONS: tuple[str, ...] = (
    "sql_write",
    "sql_insert",
    "sql_update",
    "sql_delete",
    "sql_ddl",
    "pg_write",
    "neo4j_write",
    "entity_table_mutate",
    "vault_write",
)

ALLOWED_PROJECTOR_BOOKMARK_PERMS: tuple[str, ...] = (
    "core_ops.viewport_bookmark",
)

WASI_AMBIENT_IMPORTS: tuple[str, ...] = (
    "wasi_snapshot_preview1",
    "wasi_unstable",
    "wasi:filesystem",
    "wasi:sockets",
    "wasi:http",
    "wasi:io",
    "wasi:cli",
    "wasi:fs",
    "wasi:net",
)

EDB_SCHEMA: dict[str, tuple[str, ...]] = {
    "plugin": ("symbol", "symbol", "symbol", "number"),
    "plugin_import": ("symbol", "symbol"),
    "forbidden_direct_import": ("symbol",),
    "plugin_permission": ("symbol", "symbol"),
    "sql_write_permission": ("symbol",),
    "allowed_projector_bookmark_perm": ("symbol",),
    "plugin_wasm_target": ("symbol", "symbol"),
    "plugin_wasm_fuel": ("symbol", "number"),
    "wasm_max_fuel": ("number",),
    "wasi_ambient_import": ("symbol",),
    "plugin_outbound_network": ("symbol",),
    "plugin_enclave_access": ("symbol", "symbol"),
    "plugin_forbidden_enclave": ("symbol", "symbol"),
    "canonical_plugin_id": ("symbol",),
    "max_plugin_count": ("number",),
    "adr_amendment_approved": ("symbol", "symbol"),
}

OUTPUT_SCHEMA: dict[str, tuple[str, ...]] = {
    "direct_db_fs_bypass_violation": ("symbol", "symbol"),
    "cross_enclave_access_violation": ("symbol", "symbol"),
    "stateless_projector_write_violation": ("symbol", "symbol"),
    "wasm_target_violation": ("symbol", "symbol"),
    "wasm_fuel_violation": ("symbol", "number"),
    "wasm_ambient_authority_violation": ("symbol", "symbol"),
    "plugin_201_closure_violation": ("symbol", "number", "symbol"),
    "duplicate_plugin_slot_violation": ("symbol", "symbol", "number"),
    "modulo_custody_violation": ("symbol", "symbol", "symbol"),
}

OUTPUT_RELATIONS: tuple[str, ...] = tuple(OUTPUT_SCHEMA.keys())

_INFIX_OPS: dict[str, str] = {
    ">=": "ge",
    "<=": "le",
    "!=": "ne",
    ">": "gt",
    "<": "lt",
    "=": "eq",
}
_TERM_PAT = r'(?:"(?:\\.|[^"\\])*"|[A-Za-z_]\w*|-?\d+)'
_INFIX_RE = re.compile(rf"({_TERM_PAT})\s*(>=|<=|!=|>|<|=)\s*({_TERM_PAT})")


def load_custody_pack(path: Path = PACK_PATH) -> str:
    """Read the canonical stratified Soufflé 2.5 ADR-0020 custody pack."""
    return path.read_text(encoding="utf-8")


def _souffle_dl_to_python_rules(source: str) -> str:
    kept: list[str] = []
    for raw_line in source.splitlines():
        stripped = raw_line.strip()
        if not stripped or stripped.startswith("//"):
            continue
        if stripped.startswith((".decl", ".input", ".output", ".type", ".pragma")):
            continue
        line = re.sub(r"//[^\n]*$", "", raw_line)
        line = _INFIX_RE.sub(lambda m: f"{_INFIX_OPS[m.group(2)]}({m.group(1)}, {m.group(3)})", line)
        kept.append(line)
    return "\n".join(kept)


def _normalize_import(imp: str) -> str:
    cleaned = imp.strip()
    if cleaned.startswith("std::fs::"):
        return "std::fs"
    if cleaned.startswith("wasi:filesystem/"):
        return "wasi:filesystem"
    if cleaned.startswith("wasi:sockets/"):
        return "wasi:sockets"
    if cleaned.startswith("wasi:http/"):
        return "wasi:http"
    if cleaned.startswith("wasi:io/"):
        return "wasi:io"
    if cleaned.startswith("wasi:cli/"):
        return "wasi:cli"
    return cleaned


def _manifests_to_facts(
    plugins: Sequence[Mapping[str, Any]],
    *,
    adr_amendments: Mapping[str, str] | None = None,
    max_wasm_fuel: int = DEFAULT_MAX_WASM_FUEL,
) -> dict[str, list[list[Const]]]:
    if not plugins:
        raise LogosError("VACUOUS_SPEC_ERROR", "plugins list is empty; ADR-0020 custody check would be vacuous")
    if isinstance(max_wasm_fuel, bool) or not isinstance(max_wasm_fuel, int) or max_wasm_fuel <= 0:
        raise LogosError("INVALID_DOCUMENT", "max_wasm_fuel must be a positive integer")

    facts: dict[str, list[list[Const]]] = {rel: [] for rel in EDB_SCHEMA}
    facts["forbidden_direct_import"] = [[imp] for imp in FORBIDDEN_DIRECT_IMPORTS]
    facts["sql_write_permission"] = [[perm] for perm in SQL_WRITE_PERMISSIONS]
    facts["allowed_projector_bookmark_perm"] = [[perm] for perm in ALLOWED_PROJECTOR_BOOKMARK_PERMS]
    facts["wasi_ambient_import"] = [[imp] for imp in WASI_AMBIENT_IMPORTS]
    facts["canonical_plugin_id"] = [[pid] for pid in sorted(CANONICAL_PLUGIN_IDS)]
    facts["max_plugin_count"] = [[MAX_CANONICAL_PLUGINS]]
    facts["wasm_max_fuel"] = [[max_wasm_fuel]]

    if adr_amendments:
        for pid, ref in sorted(adr_amendments.items()):
            if isinstance(ref, str) and ref.strip():
                facts["adr_amendment_approved"].append([str(pid).strip(), ref.strip()])

    seen_ids: set[str] = set()
    for idx, entry in enumerate(plugins):
        if not isinstance(entry, Mapping):
            raise LogosError("INVALID_DOCUMENT", f"plugins[{idx}] must be an object")
        pid_raw = entry.get("id")
        if not isinstance(pid_raw, str) or not pid_raw.strip():
            raise LogosError("INVALID_DOCUMENT", f"plugins[{idx}].id must be a non-empty string")
        pid = pid_raw.strip()
        if pid in seen_ids:
            raise LogosError("INVALID_DOCUMENT", f"duplicate plugin id {pid!r}")
        seen_ids.add(pid)

        raw_rt = entry.get("runtime")
        runtime: Mapping[str, Any] = raw_rt if isinstance(raw_rt, Mapping) else {}
        raw_cu = entry.get("custody")
        custody: Mapping[str, Any] = raw_cu if isinstance(raw_cu, Mapping) else {}

        pnum = entry.get("plugin_number", idx + 1)
        if isinstance(pnum, bool) or not isinstance(pnum, int):
            raise LogosError("INVALID_DOCUMENT", f"plugins[{idx}] ({pid!r}) plugin_number must be an integer")

        ptype = str(runtime.get("plugin_type") or entry.get("plugin_type") or "INTERNAL").strip().upper()
        if ptype not in ("INTERNAL", "WASM", "EXTERNAL"):
            raise LogosError("INVALID_DOCUMENT", f"plugins[{idx}] ({pid!r}) invalid plugin_type {ptype!r}")

        crole = str(custody.get("role") or entry.get("custody_role") or "core_vault_entity").strip()
        facts["plugin"].append([pid, ptype, crole, pnum])

        # Imports
        raw_imports = entry.get("imports") or runtime.get("imports") or []
        if not isinstance(raw_imports, list):
            raise LogosError("INVALID_DOCUMENT", f"plugins[{idx}] ({pid!r}) imports must be a list")
        for imp in raw_imports:
            if not isinstance(imp, str) or not imp.strip():
                raise LogosError("INVALID_DOCUMENT", f"plugins[{idx}] ({pid!r}) import must be a non-empty string")
            facts["plugin_import"].append([pid, _normalize_import(imp)])

        # Permissions (for stateless_projector write checks)
        raw_perms = entry.get("permissions") or custody.get("permissions") or custody.get("sql_permissions") or []
        if not isinstance(raw_perms, list):
            raise LogosError("INVALID_DOCUMENT", f"plugins[{idx}] ({pid!r}) permissions must be a list")
        for perm in raw_perms:
            if not isinstance(perm, str) or not perm.strip():
                raise LogosError("INVALID_DOCUMENT", f"plugins[{idx}] ({pid!r}) permission must be a non-empty string")
            facts["plugin_permission"].append([pid, perm.strip().lower()])

        # WASM target & fuel
        wasm_target = runtime.get("wasm_target", entry.get("wasm_target"))
        if wasm_target is not None:
            if not isinstance(wasm_target, str) or not wasm_target.strip():
                raise LogosError("INVALID_DOCUMENT", f"plugins[{idx}] ({pid!r}) wasm_target must be a non-empty string")
            facts["plugin_wasm_target"].append([pid, wasm_target.strip()])

        wasm_fuel = runtime.get("wasm_fuel_limit", entry.get("wasm_fuel_limit"))
        if wasm_fuel is not None:
            if isinstance(wasm_fuel, bool) or not isinstance(wasm_fuel, int):
                raise LogosError("INVALID_DOCUMENT", f"plugins[{idx}] ({pid!r}) wasm_fuel_limit must be an integer")
            facts["plugin_wasm_fuel"].append([pid, wasm_fuel])

        allow_net = bool(custody.get("allow_outbound_network", entry.get("allow_outbound_network", False)))
        if allow_net:
            facts["plugin_outbound_network"].append([pid])

        # Enclave access vs forbidden enclaves
        for enc in custody.get("forbidden_enclaves") or entry.get("forbidden_enclaves") or []:
            facts["plugin_forbidden_enclave"].append([pid, str(enc).strip()])
        for enc in entry.get("enclave_access") or custody.get("enclave_access") or []:
            facts["plugin_enclave_access"].append([pid, str(enc).strip()])

        # Per-plugin ADR amendment flag + explicit ADR reference
        amend_flag = bool(entry.get("adr_amendment_approved", False))
        amend_ref = entry.get("adr_amendment_ref")
        if amend_flag and isinstance(amend_ref, str) and amend_ref.strip():
            facts["adr_amendment_approved"].append([pid, amend_ref.strip()])

    return facts


def _run_native_souffle(
    pack_path: Path,
    facts: Mapping[str, list[list[Const]]],
    limits: Limits,
) -> Relations:
    with tempfile.TemporaryDirectory(prefix="logos-modulo-souffle-") as tmp:
        work = Path(tmp)
        facts_dir = work / "facts"
        out_dir = work / "out"
        facts_dir.mkdir()
        out_dir.mkdir()

        for rel in EDB_SCHEMA:
            with open(facts_dir / f"{rel}.facts", "w", encoding="utf-8", newline="") as stream:
                writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
                for row in facts.get(rel, []):
                    writer.writerow([str(cell) for cell in row])

        done = process.run(
            [toolchain.find("souffle"), "--no-preprocessor", "-w", "-F", facts_dir, "-D", out_dir, pack_path],
            work,
            limits,
        )
        if done.returncode != 0:
            raise LogosError("SOLVER_ERROR", f"souffle failed on {pack_path.name}: {done.stderr[-2000:]}")

        derived: Relations = {}
        for rel, schema in OUTPUT_SCHEMA.items():
            csv_path = out_dir / f"{rel}.csv"
            rows_set: set[Row] = set()
            if csv_path.is_file():
                with open(csv_path, encoding="utf-8", newline="") as stream:
                    for raw in csv.reader(stream, delimiter="\t"):
                        if raw:
                            typed = tuple(
                                int(raw[c]) if schema[c] == "number" else raw[c]
                                for c in range(len(schema))
                            )
                            rows_set.add(typed)
            derived[rel] = rows_set
        return derived


def canonical_catalog_manifests(*, default_wasm_fuel: int = 1_000_000) -> list[dict[str, Any]]:
    """Build valid baseline ADR-0020 manifests for all 200 canonical plugins (#001-#200)."""
    manifests: list[dict[str, Any]] = []
    for p in CANONICAL_PLUGINS:
        runtime: dict[str, Any] = {
            "plugin_type": p.plugin_type,
            "wasm_target": "wasm32-unknown-unknown" if p.plugin_type == "WASM" else None,
            "wasm_fuel_limit": default_wasm_fuel if p.plugin_type == "WASM" else None,
        }
        manifests.append({
            "plugin_number": p.number,
            "id": p.id,
            "pack": p.pack,
            "runtime": runtime,
            "custody": {
                "role": p.custody_role,
                "default_tlp": f"TLP:{p.default_tlp}",
                "allow_outbound_network": p.custody_role == "protocol_bridge" and p.plugin_type != "WASM",
                "permissions": ["core_ops.viewport_bookmark"] if p.custody_role == "stateless_projector" else [],
            },
            "imports": ["@modulo/core"],
        })
    return manifests


def check_modulo_custody(
    plugins: Sequence[Mapping[str, Any]],
    *,
    name: str = "modulo_200_custody_audit",
    adr_amendments: Mapping[str, str] | None = None,
    max_wasm_fuel: int = DEFAULT_MAX_WASM_FUEL,
    run_souffle: bool = True,
    require_souffle: bool = False,
    fail_on_violation: bool = True,
    limits: Limits = Limits(),  # noqa: B008
) -> dict[str, Any]:
    """Verify all 4 ADR-0020 architectural custody invariants across Modulo plugins with Soufflé 2.5 parity.

    Checks:
    1. No direct ``pg``, ``neo4j-driver``, or ``std::fs`` import bypass (``SAB-LIFE-03``).
    2. ``stateless_projector`` zero SQL write permissions.
    3. ``WASM`` zero-ambient-authority (``wasm32-unknown-unknown``, bounded ``wasm_fuel_limit``,
       no WASI net/fs imports, no outbound network).
    4. Closure gate against Plugin ``#201`` unless explicit ADR amendment flag + reference.
    """
    pack_source = load_custody_pack(PACK_PATH)
    pack_sha = file_digest(PACK_PATH)
    plugin_list = list(plugins)

    def _run() -> Outcome:
        normalized = _manifests_to_facts(
            plugin_list,
            adr_amendments=adr_amendments,
            max_wasm_fuel=max_wasm_fuel,
        )
        py_rules = _souffle_dl_to_python_rules(pack_source)
        program = Program.read(py_rules, normalized)
        strata = program.strata()
        model = solve(program)

        py_derived: Relations = {rel: set(model.relations.get(rel, set())) for rel in OUTPUT_RELATIONS}
        claims_list: list[dict[str, Any]] = [claim("stratified_pack_evaluation", BOUNDED)]
        souffle_verified = False
        counterexample = None
        error: tuple[str, str] | None = None

        if run_souffle:
            if toolchain.available("souffle"):
                souffle_derived = _run_native_souffle(PACK_PATH, normalized, limits)
                souffle_verified = True
                mismatches = [rel for rel in OUTPUT_RELATIONS if souffle_derived.get(rel, set()) != py_derived[rel]]
                if mismatches:
                    claims_list.append(claim("souffle_parity", REFUTED, f"mismatch on {', '.join(mismatches)}"))
                    bad = mismatches[0]
                    counterexample = trace(
                        name,
                        "souffle_parity",
                        "relation",
                        [(None, {
                            "relation": bad,
                            "python": [list(r) for r in sorted(py_derived[bad])[:5]],
                            "souffle": [list(r) for r in sorted(souffle_derived.get(bad, set()))[:5]],
                        })],
                        source="logos-datalog",
                    )
                else:
                    claims_list.append(claim("souffle_parity", BOUNDED))
            elif require_souffle:
                claims_list.append(claim("souffle_parity", UNKNOWN, "TOOL_UNAVAILABLE: souffle is not installed"))
                error = ("TOOL_UNAVAILABLE", "souffle 2.5 binary is not installed")

        direct_bypass = [
            {"plugin_id": str(r[0]), "import": str(r[1]), "because": model.leaves("direct_db_fs_bypass_violation", r)}
            for r in model.rows("direct_db_fs_bypass_violation")
        ]
        cross_enclave = [
            {"plugin_id": str(r[0]), "enclave": str(r[1]), "because": model.leaves("cross_enclave_access_violation", r)}
            for r in model.rows("cross_enclave_access_violation")
        ]
        projector_writes = [
            {"plugin_id": str(r[0]), "permission": str(r[1]), "because": model.leaves("stateless_projector_write_violation", r)}
            for r in model.rows("stateless_projector_write_violation")
        ]
        wasm_target = [
            {"plugin_id": str(r[0]), "target": str(r[1]), "because": model.leaves("wasm_target_violation", r)}
            for r in model.rows("wasm_target_violation")
        ]
        wasm_fuel = [
            {"plugin_id": str(r[0]), "fuel": int(r[1]), "because": model.leaves("wasm_fuel_violation", r)}
            for r in model.rows("wasm_fuel_violation")
        ]
        wasm_ambient = [
            {"plugin_id": str(r[0]), "capability": str(r[1]), "because": model.leaves("wasm_ambient_authority_violation", r)}
            for r in model.rows("wasm_ambient_authority_violation")
        ]
        closure_201 = [
            {
                "plugin_id": str(r[0]),
                "plugin_number": int(r[1]),
                "reason": str(r[2]),
                "because": model.leaves("plugin_201_closure_violation", r),
            }
            for r in model.rows("plugin_201_closure_violation")
        ]
        dup_slots = [
            {
                "plugin_a": str(r[0]),
                "plugin_b": str(r[1]),
                "plugin_number": int(r[2]),
                "because": model.leaves("duplicate_plugin_slot_violation", r),
            }
            for r in model.rows("duplicate_plugin_slot_violation")
        ]
        violations = [
            {
                "invariant_id": str(r[0]),
                "plugin_id": str(r[1]),
                "detail": str(r[2]),
                "because": model.leaves("modulo_custody_violation", r),
            }
            for r in model.rows("modulo_custody_violation")
        ]

        inv1_bad = len(direct_bypass) + len(cross_enclave)
        inv2_bad = len(projector_writes)
        inv3_bad = len(wasm_target) + len(wasm_fuel) + len(wasm_ambient)
        inv4_bad = len(closure_201) + len(dup_slots)

        if fail_on_violation:
            claims_list.extend([
                claim("inv1_no_direct_db_fs_bypass", REFUTED if inv1_bad else BOUNDED,
                      f"{inv1_bad} direct DB/FS or enclave bypass(es)" if inv1_bad else ""),
                claim("inv2_stateless_projector_read_only", REFUTED if inv2_bad else BOUNDED,
                      f"{inv2_bad} stateless_projector SQL write violation(s)" if inv2_bad else ""),
                claim("inv3_wasm_zero_ambient_authority", REFUTED if inv3_bad else BOUNDED,
                      f"{inv3_bad} WASM target/fuel/ambient-authority violation(s)" if inv3_bad else ""),
                claim("inv4_closure_gate_200_plugins", REFUTED if inv4_bad else BOUNDED,
                      f"{inv4_bad} plugin #201 closure or duplicate-slot violation(s)" if inv4_bad else ""),
            ])
            if violations and counterexample is None:
                counterexample = trace(
                    name,
                    "modulo_200_custody_invariants",
                    "relation",
                    [(None, {
                        "violation_count": len(violations),
                        "first_violation": violations[0],
                        "by_invariant": {
                            "inv1_direct_bypass": inv1_bad,
                            "inv2_projector_write": inv2_bad,
                            "inv3_wasm_ambient": inv3_bad,
                            "inv4_plugin_201_closure": inv4_bad,
                        },
                    })],
                    source="logos-datalog+souffle" if souffle_verified else "logos-datalog",
                    minimal=True,
                )

        status = worst(claims_list)
        return Outcome(
            status,
            bounds={
                "plugins_checked": len(plugin_list),
                "canonical_catalog_size": MAX_CANONICAL_PLUGINS,
                "strata": len(strata),
                "souffle_verified": souffle_verified,
            },
            claims=claims_list,
            counterexample=counterexample,
            error=error if status == UNKNOWN else None,
            statistics={
                "rules": len(program.rules),
                "plugins_checked": len(plugin_list),
                "violations": len(violations),
                "inv1_direct_bypass": inv1_bad,
                "inv2_projector_write": inv2_bad,
                "inv3_wasm_ambient": inv3_bad,
                "inv4_plugin_201_closure": inv4_bad,
            },
            result={
                "pack": PACK_PATH.name,
                "pack_sha256": pack_sha,
                "souffle_verified": souffle_verified,
                "clean": len(violations) == 0,
                "canonical_catalog_size": MAX_CANONICAL_PLUGINS,
                "plugins_checked": len(plugin_list),
                "violations": violations,
                "direct_db_fs_bypass_violations": direct_bypass,
                "cross_enclave_access_violations": cross_enclave,
                "stateless_projector_write_violations": projector_writes,
                "wasm_target_violations": wasm_target,
                "wasm_fuel_violations": wasm_fuel,
                "wasm_ambient_authority_violations": wasm_ambient,
                "plugin_201_closure_violations": closure_201,
                "duplicate_plugin_slot_violations": dup_slots,
                "derived": {rel: [list(r) for r in model.rows(rel)] for rel in OUTPUT_RELATIONS},
            },
        )

    souffle_dig = toolchain.entry_digest("souffle") if (run_souffle and toolchain.available("souffle")) else None
    backend_ver = f"{__version__}+{toolchain.lock()['souffle']['version']}" if run_souffle else __version__
    return issue(
        Subject(
            name,
            "datalog",
            {"plugin_count": len(plugin_list), "max_wasm_fuel": max_wasm_fuel, "adr_amendments": dict(adr_amendments or {})},
            files={PACK_PATH.name: pack_sha},
        ),
        Backend("logos-datalog+souffle" if run_souffle else "logos-datalog", backend_ver, souffle_dig, "in-process"),
        _run,
    )
