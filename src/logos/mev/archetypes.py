"""Stratified Soufflé 2.5 & Python Datalog matcher for Long-Tail MEV archetypes LT-01..LT-06 (MEV-105).

Evaluates ``pack-longtail-mev-v1.dl`` over normalized ``basanos.facts-v1`` tables with transitive
inherited-modifier guard resolution (``inherits_modifier`` / ``transitively_guarded``) so
keeper-disguised cranks (``SAB-MEV-03``) are strictly excluded from ``no_authz_guard``.
Cross-checks Python stratified Datalog against the native Soufflé 2.5 binary when installed.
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

PACK_PATH = Path(__file__).with_name("pack-longtail-mev-v1.dl")
DEFAULT_LIQUIDITY_FLOOR = 25_000

ARCHETYPES: tuple[str, ...] = ("LT-01", "LT-02", "LT-03", "LT-04", "LT-05", "LT-06")

# EDB schema: relation_name -> tuple of column types ("symbol" | "number")
EDB_SCHEMA: dict[str, tuple[str, ...]] = {
    "external_callable": ("symbol",),
    "entrypoints": ("symbol",),
    "call_edges": ("symbol", "symbol"),
    "authz_predicates": ("symbol", "symbol"),
    "contract_inherits": ("symbol", "symbol"),
    "contract_defines": ("symbol", "symbol"),
    "has_modifier": ("symbol", "symbol"),
    "modifier_defined_in": ("symbol", "symbol"),
    "modifier_calls": ("symbol", "symbol"),
    "modifier_authz": ("symbol", "symbol"),
    "overrides_fn": ("symbol", "symbol"),
    "inherits_modifier_edge": ("symbol", "symbol"),
    "fork_delta_modified": ("symbol",),
    "writes_reserve_or_fee": ("symbol",),
    "token_outflow_on_call": ("symbol",),
    "depends_on_accrued_delta": ("symbol",),
    "time_monotonic_discount": ("symbol",),
    "collateral_seize": ("symbol",),
    "health_check_gate": ("symbol",),
    "reads_external_oracle": ("symbol", "symbol"),
    "price_lag_window": ("symbol",),
    "mint_or_liquidate": ("symbol",),
    "token_quirk": ("symbol", "symbol"),
    "held_by_standard_adapter": ("symbol", "symbol"),
    "cached_balance_accounting": ("symbol",),
    "chora_csr_cycle": ("symbol", "number", "number"),
    "liquidity_floor": ("number",),
}

OUTPUT_RELATIONS: tuple[str, ...] = (
    "inherits_modifier",
    "transitively_guarded",
    "no_authz_guard",
    "rejected_guarded_crank",
    "match_lt01",
    "match_lt02",
    "match_lt03",
    "match_lt04",
    "match_lt05",
    "match_lt06",
    "archetype_match",
)

_INFIX_OPS: dict[str, str] = {
    ">=": "ge",
    "<=": "le",
    "!=": "ne",
    ">": "gt",
    "<": "lt",
    "=": "eq",
}
_INFIX_RE = re.compile(r"\b([A-Za-z_]\w*|-?\d+)\s*(>=|<=|!=|>|<|=)\s*([A-Za-z_]\w*|-?\d+)\b")


def load_pack_source(path: Path = PACK_PATH) -> str:
    """Read the canonical stratified Soufflé 2.5 Datalog pack."""
    return path.read_text(encoding="utf-8")


def _souffle_dl_to_python_rules(source: str) -> str:
    """Strip Soufflé ``.decl``/``.input``/``.output`` directives and lower infix comparisons for ``Program.read``."""
    kept_lines: list[str] = []
    for raw_line in source.splitlines():
        stripped = raw_line.strip()
        if not stripped or stripped.startswith("//"):
            continue
        if stripped.startswith((".decl", ".input", ".output", ".type", ".pragma")):
            continue
        # Strip trailing line comments safely
        line = re.sub(r"//[^\n]*$", "", raw_line)
        line = _INFIX_RE.sub(lambda m: f"{_INFIX_OPS[m.group(2)]}({m.group(1)}, {m.group(3)})", line)
        kept_lines.append(line)
    return "\n".join(kept_lines)


def _coerce_cell(rel: str, idx: int, col: int, col_type: str, value: Any) -> Const:
    if col_type == "number":
        if isinstance(value, bool):
            raise LogosError("INVALID_DOCUMENT", f"{rel}[{idx}][{col}] must be an integer, not bool")
        if isinstance(value, int):
            return value
        if isinstance(value, str):
            try:
                return int(value.strip())
            except ValueError as exc:
                raise LogosError("INVALID_DOCUMENT", f"{rel}[{idx}][{col}] must be an integer: {value!r}") from exc
        if isinstance(value, float) and value.is_integer():
            return int(value)
        raise LogosError("INVALID_DOCUMENT", f"{rel}[{idx}][{col}] must be an integer, got {value!r}")
    if isinstance(value, (str, int, float)) and not isinstance(value, bool):
        text = str(value).strip()
        if "\t" in text or "\n" in text or "\r" in text:
            raise LogosError("INVALID_DOCUMENT", f"{rel}[{idx}][{col}] contains forbidden control whitespace")
        return text
    raise LogosError("INVALID_DOCUMENT", f"{rel}[{idx}][{col}] must be a symbol string, got {value!r}")


def load_mev_facts_tsv(directory: Path | str) -> dict[str, list[list[Any]]]:
    """Load ``basanos.facts-v1`` and MEV-105 TSV files from ``directory``."""
    base = Path(directory)
    if not base.is_dir():
        raise LogosError("INVALID_DOCUMENT", f"facts directory does not exist: {base}")
    tables: dict[str, list[list[Any]]] = {}
    for rel in EDB_SCHEMA:
        path = base / f"{rel}.facts"
        if not path.is_file():
            path = base / f"{rel}.tsv"
        if not path.is_file():
            tables[rel] = []
            continue
        rows: list[list[Any]] = []
        with open(path, encoding="utf-8", newline="") as stream:
            for raw in csv.reader(stream, delimiter="\t"):
                if not raw or all(not c.strip() for c in raw):
                    continue
                rows.append([c.strip() for c in raw])
        tables[rel] = rows
    return tables


def _normalize_mev_facts(
    raw: Mapping[str, Sequence[Any]],
    *,
    liquidity_floor: int | None = None,
) -> dict[str, list[list[Const]]]:
    normalized: dict[str, list[list[Const]]] = {}
    for rel, schema in EDB_SCHEMA.items():
        val = raw.get(rel, ())
        if not isinstance(val, Sequence) or isinstance(val, (str, bytes)):
            raise LogosError("INVALID_DOCUMENT", f"fact table {rel!r} must be a sequence of rows")
        rows: list[list[Const]] = []
        arity = len(schema)
        for idx, row in enumerate(val):
            if arity == 1 and isinstance(row, (str, int)) and not isinstance(row, bool):
                cells: Sequence[Any] = [row]
            elif isinstance(row, Sequence) and not isinstance(row, (str, bytes)):
                if len(row) < arity:
                    if rel in ("authz_predicates", "modifier_authz") and len(row) == 1:
                        cells = [row[0], "authz"]
                    else:
                        raise LogosError("INVALID_DOCUMENT", f"{rel}[{idx}] requires {arity} column(s), got {len(row)}")
                else:
                    cells = row[:arity]
            else:
                raise LogosError("INVALID_DOCUMENT", f"{rel}[{idx}] must be a row of {arity} column(s)")
            rows.append([_coerce_cell(rel, idx, c, schema[c], cells[c]) for c in range(arity)])
        normalized[rel] = rows

    # Ensure liquidity_floor is populated when chora_csr_cycle or override is present
    if liquidity_floor is not None:
        if isinstance(liquidity_floor, bool) or not isinstance(liquidity_floor, int) or liquidity_floor < 0:
            raise LogosError("INVALID_DOCUMENT", "liquidity_floor must be a non-negative integer")
        normalized["liquidity_floor"] = [[liquidity_floor]]
    elif not normalized["liquidity_floor"]:
        normalized["liquidity_floor"] = [[DEFAULT_LIQUIDITY_FLOOR]]

    return normalized


def _run_native_souffle(
    pack_path: Path,
    facts: Mapping[str, list[list[Const]]],
    limits: Limits,
) -> Relations:
    """Execute the native Soufflé 2.5 binary directly on ``pack-longtail-mev-v1.dl``."""
    with tempfile.TemporaryDirectory(prefix="logos-mev-souffle-") as tmp:
        work = Path(tmp)
        facts_dir = work / "facts"
        out_dir = work / "out"
        facts_dir.mkdir()
        out_dir.mkdir()

        for rel in EDB_SCHEMA:
            rows = facts.get(rel, [])
            with open(facts_dir / f"{rel}.facts", "w", encoding="utf-8", newline="") as stream:
                writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
                for row in rows:
                    writer.writerow([str(cell) for cell in row])

        done = process.run(
            [toolchain.find("souffle"), "--no-preprocessor", "-w", "-F", facts_dir, "-D", out_dir, pack_path],
            work,
            limits,
        )
        if done.returncode != 0:
            raise LogosError("SOLVER_ERROR", f"souffle failed on {pack_path.name}: {done.stderr[-2000:]}")

        derived: Relations = {}
        for rel in OUTPUT_RELATIONS:
            csv_path = out_dir / f"{rel}.csv"
            rows_set: set[Row] = set()
            if csv_path.is_file():
                with open(csv_path, encoding="utf-8", newline="") as stream:
                    for raw in csv.reader(stream, delimiter="\t"):
                        if raw:
                            rows_set.add(tuple(raw))
            derived[rel] = rows_set
        return derived


def match_longtail_mev_archetypes(
    facts: Mapping[str, Sequence[Any]] | Path | str,
    *,
    name: str = "longtail_mev_archetypes",
    liquidity_floor: int | None = None,
    run_souffle: bool = True,
    require_souffle: bool = False,
    limits: Limits = Limits(),  # noqa: B008
) -> dict[str, Any]:
    """Match Long-Tail MEV archetypes ``LT-01``..``LT-06`` over ``basanos.facts-v1`` tables.

    Evaluates ``pack-longtail-mev-v1.dl`` using Logos's deterministic stratified Python Datalog
    engine (yielding full provenance leaves) and cross-checks against the native Soufflé 2.5 binary
    whenever available. Transitive inherited-modifier guards (``inherits_modifier`` /
    ``transitively_guarded``) strictly exclude keeper-disguised cranks (``SAB-MEV-03``) from
    ``no_authz_guard`` and ``match_lt02``.
    """
    loaded: Mapping[str, Sequence[Any]] = load_mev_facts_tsv(facts) if isinstance(facts, (Path, str)) else dict(facts)
    pack_source = load_pack_source(PACK_PATH)
    pack_sha = file_digest(PACK_PATH)

    def _run() -> Outcome:
        normalized = _normalize_mev_facts(loaded, liquidity_floor=liquidity_floor)
        total_input_facts = sum(len(rows) for rel, rows in normalized.items() if rel != "liquidity_floor")
        if total_input_facts == 0:
            raise LogosError(
                "VACUOUS_SPEC_ERROR",
                "no basanos.facts-v1 or MEV structural facts supplied; archetype matching would be vacuous",
            )

        py_rules = _souffle_dl_to_python_rules(pack_source)
        program = Program.read(py_rules, normalized)
        # Verify stratification explicitly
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

        matches: list[dict[str, Any]] = []
        by_archetype: dict[str, list[dict[str, Any]]] = {arch: [] for arch in ARCHETYPES}
        for row in model.rows("archetype_match"):
            arch, target, detail = str(row[0]), str(row[1]), str(row[2])
            entry = {
                "archetype": arch,
                "target": target,
                "detail": detail,
                "because": model.leaves("archetype_match", row),
            }
            matches.append(entry)
            if arch in by_archetype:
                by_archetype[arch].append(entry)

        rejected_guarded: list[dict[str, Any]] = []
        for row in model.rows("rejected_guarded_crank"):
            fn = str(row[0])
            rejected_guarded.append({
                "fn": fn,
                "reason": "transitively_guarded",
                "because": model.leaves("rejected_guarded_crank", row),
            })

        status = worst(claims_list)
        return Outcome(
            status,
            bounds={
                "facts": total_input_facts,
                "strata": len(strata),
                "souffle_verified": souffle_verified,
            },
            claims=claims_list,
            counterexample=counterexample,
            error=error if status == UNKNOWN else None,
            statistics={
                "rules": len(program.rules),
                "matches": len(matches),
                "transitively_guarded": len(py_derived["transitively_guarded"]),
                "no_authz_guard": len(py_derived["no_authz_guard"]),
                "rejected_guarded_cranks": len(rejected_guarded),
            },
            result={
                "pack": PACK_PATH.name,
                "pack_sha256": pack_sha,
                "souffle_verified": souffle_verified,
                "matches": matches,
                "by_archetype": by_archetype,
                "inherits_modifier": [list(r) for r in model.rows("inherits_modifier")],
                "transitively_guarded": [str(r[0]) for r in model.rows("transitively_guarded")],
                "no_authz_guard": [str(r[0]) for r in model.rows("no_authz_guard")],
                "rejected_guarded_cranks": rejected_guarded,
                "derived": {rel: [list(r) for r in model.rows(rel)] for rel in OUTPUT_RELATIONS},
            },
        )

    souffle_dig = toolchain.entry_digest("souffle") if (run_souffle and toolchain.available("souffle")) else None
    backend_ver = f"{__version__}+{toolchain.lock()['souffle']['version']}" if run_souffle else __version__
    return issue(
        Subject(
            name,
            "datalog",
            {"tables": sorted(loaded.keys()), "liquidity_floor": liquidity_floor},
            files={PACK_PATH.name: pack_sha},
        ),
        Backend("logos-datalog+souffle" if run_souffle else "logos-datalog", backend_ver, souffle_dig, "in-process"),
        _run,
    )
