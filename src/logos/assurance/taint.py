"""Stratified Datalog taint and reachability evaluator over ``basanos.facts-v1`` tables (BASANOS-227).

Evaluates call reachability, interprocedural taint flow, and authorization-unguarded sink exposure
over ``call_edges``, ``dataflow_edges``, ``entrypoints``, ``external_sinks``, and ``authz_predicates``
(loaded from TSV files or in-memory tables), cross-checking against Soufflé when available.
"""

from __future__ import annotations

import csv
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Any

from .. import __version__, toolchain
from ..contracts import LogosError
from ..counterexample import trace
from ..receipt import BOUNDED, REFUTED, UNKNOWN, Backend, Outcome, Subject, claim, issue, worst
from ..runners import datalog
from ..runners.datalog import Program, solve
from ..runners.process import Limits

FACT_TABLES = (
    "call_edges",
    "dataflow_edges",
    "entrypoints",
    "external_sinks",
    "authz_predicates",
    "sanitizers",
)

_HEADER_HINTS: dict[str, set[str]] = {
    "call_edges": {"caller", "callee", "src", "dst", "source", "target", "from", "to", "kind", "file", "line"},
    "dataflow_edges": {"source", "target", "src", "dst", "from", "to", "producer", "consumer", "kind", "file", "line"},
    "entrypoints": {"symbol", "symbol_id", "entrypoint", "id", "name", "kind", "language", "substrate", "file", "line"},
    "external_sinks": {"symbol", "symbol_id", "sink", "sink_kind", "kind", "id", "language", "file", "line"},
    "authz_predicates": {"symbol", "symbol_id", "predicate", "guard", "enforcer", "id", "kind", "file", "line"},
    "sanitizers": {"symbol", "symbol_id", "sanitizer", "id", "name", "kind", "file", "line"},
}

DEFAULT_TAINT_RULES = """
% Stratum 0: base authorization & positive reachability
guarded(S) :- authz_predicates(S, _).

call_reachable(E, E) :- entrypoints(E).
call_reachable(E, Callee) :- call_reachable(E, Mid), call_edges(Mid, Callee).

% Stratum 1: stratified negation over sanitizers and authz guards
tainted(E, E) :- entrypoints(E), not sanitizers(E).
tainted(E, Dst) :- tainted(E, Src), dataflow_edges(Src, Dst), not sanitizers(Dst).
tainted(E, Callee) :- tainted(E, Caller), call_edges(Caller, Callee), not sanitizers(Callee).

unguarded_call(E, E) :- entrypoints(E), not guarded(E).
unguarded_call(E, Callee) :- unguarded_call(E, Mid), call_edges(Mid, Callee), not guarded(Callee).

unguarded_taint(E, E) :- entrypoints(E), not guarded(E), not sanitizers(E).
unguarded_taint(E, Dst) :- unguarded_taint(E, Src), dataflow_edges(Src, Dst), not guarded(Dst), not sanitizers(Dst).
unguarded_taint(E, Callee) :- unguarded_taint(E, Caller), call_edges(Caller, Callee), not guarded(Callee), not sanitizers(Callee).

reachable_sink(E, S, Kind) :- call_reachable(E, S), external_sinks(S, Kind).
tainted_sink(E, S, Kind) :- tainted(E, S), external_sinks(S, Kind).
unguarded_reachable_sink(E, S, Kind) :- unguarded_call(E, S), external_sinks(S, Kind).
unguarded_tainted_sink(E, S, Kind) :- unguarded_taint(E, S), external_sinks(S, Kind).
""".strip()

DEFAULT_OUTPUTS = (
    "call_reachable",
    "tainted",
    "reachable_sink",
    "tainted_sink",
    "unguarded_reachable_sink",
    "unguarded_tainted_sink",
)


def _is_header_row(table: str, row: Sequence[str]) -> bool:
    if not row:
        return False
    hints = _HEADER_HINTS.get(table, set())
    lowered = [cell.strip().lower() for cell in row]
    return bool(lowered) and all(cell in hints for cell in lowered[:2])


def load_facts_tsv(directory: Path | str) -> dict[str, list[list[str]]]:
    """Load ``basanos.facts-v1`` TSV tables from ``directory`` into normalized fact lists."""
    base = Path(directory)
    if not base.is_dir():
        raise LogosError("INVALID_DOCUMENT", f"facts directory does not exist: {base}")
    tables: dict[str, list[list[str]]] = {}
    for table in FACT_TABLES:
        path = base / f"{table}.tsv"
        if not path.is_file():
            tables[table] = []
            continue
        rows: list[list[str]] = []
        with open(path, encoding="utf-8", newline="") as stream:
            reader = csv.reader(stream, delimiter="\t")
            for idx, raw in enumerate(reader):
                if not raw or all(not cell.strip() for cell in raw):
                    continue
                if idx == 0 and _is_header_row(table, raw):
                    continue
                rows.append([cell.strip() for cell in raw])
        tables[table] = rows
    return tables


def _normalize_facts(raw: Mapping[str, Sequence[Sequence[Any]]]) -> dict[str, list[list[Any]]]:
    def _rows(name: str) -> Sequence[Sequence[Any]]:
        val = raw.get(name, ())
        if not isinstance(val, Sequence) or isinstance(val, (str, bytes)):
            raise LogosError("INVALID_DOCUMENT", f"fact table {name!r} must be a sequence of rows")
        return val

    def _pair(name: str) -> list[list[Any]]:
        out: list[list[Any]] = []
        for idx, row in enumerate(_rows(name)):
            if not isinstance(row, Sequence) or isinstance(row, (str, bytes)) or len(row) < 2:
                raise LogosError("INVALID_DOCUMENT", f"{name}[{idx}] must have at least 2 columns")
            out.append([row[0], row[1]])
        return out

    def _unary(name: str) -> list[list[Any]]:
        out: list[list[Any]] = []
        for idx, row in enumerate(_rows(name)):
            if isinstance(row, str):
                out.append([row])
            elif isinstance(row, Sequence) and not isinstance(row, bytes) and len(row) >= 1:
                out.append([row[0]])
            else:
                raise LogosError("INVALID_DOCUMENT", f"{name}[{idx}] must have at least 1 column")
        return out

    def _pair_with_default(name: str, default_second: str) -> list[list[Any]]:
        out: list[list[Any]] = []
        for idx, row in enumerate(_rows(name)):
            if isinstance(row, str):
                out.append([row, default_second])
            elif isinstance(row, Sequence) and not isinstance(row, bytes) and len(row) >= 1:
                second = row[1] if len(row) >= 2 and row[1] != "" else default_second
                out.append([row[0], second])
            else:
                raise LogosError("INVALID_DOCUMENT", f"{name}[{idx}] must have at least 1 column")
        return out

    normalized: dict[str, list[list[Any]]] = {
        "call_edges": _pair("call_edges"),
        "dataflow_edges": _pair("dataflow_edges"),
        "entrypoints": _unary("entrypoints"),
        "external_sinks": _pair_with_default("external_sinks", "external"),
        "authz_predicates": _pair_with_default("authz_predicates", "authz"),
        "sanitizers": _unary("sanitizers"),
    }
    # Preserve any caller-supplied extra relations for custom rules.
    for key, value in raw.items():
        if key not in normalized:
            if not isinstance(value, Sequence) or isinstance(value, (str, bytes)):
                raise LogosError("INVALID_DOCUMENT", f"fact table {key!r} must be a sequence of rows")
            normalized[key] = [list(r) for r in value]
    return normalized


def evaluate_facts_taint(
    facts: Mapping[str, Sequence[Sequence[Any]]] | Path | str,
    *,
    name: str = "facts_taint_reachability",
    rules: str = DEFAULT_TAINT_RULES,
    outputs: Sequence[str] = DEFAULT_OUTPUTS,
    run_souffle: bool = True,
    fail_on_unguarded: bool = False,
    limits: Limits = Limits(),  # noqa: B008
) -> dict[str, Any]:
    """Run stratified Datalog taint/reachability analysis over ``basanos.facts-v1`` tables.

    Cross-checks against Soufflé when installed and returns provenance leaves for every
    derived taint/reachability finding.
    """
    loaded = load_facts_tsv(facts) if isinstance(facts, (Path, str)) else dict(facts)
    out_names = list(outputs)
    if not out_names:
        raise LogosError("INVALID_DOCUMENT", "outputs must be non-empty")

    def _run() -> Outcome:
        normalized = _normalize_facts(loaded)
        if not normalized["entrypoints"]:
            raise LogosError("VACUOUS_SPEC_ERROR", "entrypoints table is empty; taint/reachability evaluation would be vacuous")
        if not normalized["call_edges"] and not normalized["dataflow_edges"] and not normalized["external_sinks"]:
            raise LogosError("VACUOUS_SPEC_ERROR", "no call_edges, dataflow_edges, or external_sinks supplied")

        program = Program.read(rules, normalized)
        if missing := [n for n in out_names if n not in program.arity]:
            raise LogosError("INVALID_DOCUMENT", f"no rule or fact mentions {', '.join(missing)}")
        model = solve(program)
        derived_sets = {n: model.relations[n] for n in out_names}
        derived_lists = {n: [list(row) for row in model.rows(n)] for n in out_names}

        claims_list: list[dict[str, Any]] = [claim("stratified_evaluation", BOUNDED)]
        error: tuple[str, str] | None = None
        souffle_checked = False
        counterexample = None

        if run_souffle:
            if toolchain.available("souffle"):
                souffle_out = datalog.souffle(program, out_names, limits)
                souffle_checked = True
                mismatches = [n for n in out_names if souffle_out.get(n, set()) != derived_sets[n]]
                if mismatches:
                    claims_list.append(claim("souffle_agrees", REFUTED, f"mismatch on {', '.join(mismatches)}"))
                    bad = mismatches[0]
                    counterexample = trace(
                        name,
                        "souffle_agrees",
                        "relation",
                        [(None, {"output": bad, "python": derived_lists[bad][:5], "souffle": [list(r) for r in sorted(souffle_out.get(bad, set()))[:5]]})],
                        source="logos-datalog",
                    )
                else:
                    claims_list.append(claim("souffle_agrees", BOUNDED))
            else:
                claims_list.append(claim("souffle_agrees", UNKNOWN, "TOOL_UNAVAILABLE: souffle is not installed"))
                error = ("TOOL_UNAVAILABLE", "souffle is not installed")

        # Build deterministic provenance records for high-signal sink exposures
        findings: list[dict[str, Any]] = []
        for row in model.rows("unguarded_tainted_sink") if "unguarded_tainted_sink" in model.relations else []:
            findings.append({
                "kind": "unguarded_tainted_sink",
                "entrypoint": row[0],
                "sink": row[1],
                "sink_kind": row[2],
                "because": model.leaves("unguarded_tainted_sink", row),
            })

        if fail_on_unguarded and findings:
            claims_list.append(claim("no_unguarded_tainted_sinks", REFUTED, f"{len(findings)} unguarded tainted sink(s) reachable"))
            if counterexample is None:
                counterexample = trace(
                    name,
                    "no_unguarded_tainted_sinks",
                    "relation",
                    [(None, findings[0])],
                    source="logos-datalog",
                    minimal=True,
                )
        elif fail_on_unguarded:
            claims_list.append(claim("no_unguarded_tainted_sinks", BOUNDED))

        status = worst(claims_list)
        total_facts = sum(len(rows) for rows in program.facts.values())
        return Outcome(
            status,
            bounds={"facts": total_facts, "souffle_verified": souffle_checked},
            claims=claims_list,
            counterexample=counterexample,
            error=error if status == UNKNOWN else None,
            statistics={
                "rules": len(program.rules),
                "derived": sum(len(rows) for rows in derived_lists.values()),
                "unguarded_tainted_sinks": len(findings),
            },
            result={
                "derived": derived_lists,
                "findings": findings,
                "souffle_verified": souffle_checked,
            },
        )

    digest = toolchain.entry_digest("souffle") if (run_souffle and toolchain.available("souffle")) else None
    backend_version = f"{__version__}+{toolchain.lock()['souffle']['version']}" if run_souffle else __version__
    return issue(
        Subject(name, "datalog", {"tables": sorted(loaded.keys()), "outputs": out_names}),
        Backend("logos-datalog+souffle" if run_souffle else "logos-datalog", backend_version, digest, "in-process"),
        _run,
    )
