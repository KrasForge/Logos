"""Stratified Soufflé 2.5 & Python Datalog hardware security evaluator (ADR-0018, MORPHE-104).

Evaluates ``pack-hw-security-v1.dl`` over normalized ``basanos.facts-v1`` (``hw_rtl``) tables with
live Soufflé 2.5 parity, detecting:
- ``SAB-HW-02``: Unsynchronized multi-bit bus CDC crossings and async-reset combinational glitches.
- ``SAB-HW-04``: Secret key-to-debug/JTAG/UART/MMIO non-interference taint, rare-trigger hardware
  trojan cones, and missing lock-bit enforcement.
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

PACK_PATH = Path(__file__).with_name("pack-hw-security-v1.dl")
DEFAULT_MIN_TROJAN_FANIN = 8
DEFAULT_MIN_TROJAN_RARE_BITS = 16

EDB_SCHEMA: dict[str, tuple[str, ...]] = {
    "signal_clock": ("symbol", "symbol"),
    "signal_width": ("symbol", "number"),
    "signal_flow": ("symbol", "symbol"),
    "cdc_sync_edge": ("symbol", "symbol", "symbol"),
    "async_reset_net": ("symbol",),
    "comb_logic_output": ("symbol",),
    "async_reset_sink": ("symbol", "symbol"),
    "reset_sync_bridge": ("symbol",),
    "secret_key_signal": ("symbol",),
    "observable_sink": ("symbol", "symbol"),
    "mask_or_zeroize_gate": ("symbol",),
    "trigger_cone": ("symbol", "number", "number"),
    "gates_privilege_or_mux": ("symbol", "symbol"),
    "trojan_threshold": ("number", "number"),
    "lock_protected_reg": ("symbol", "symbol"),
    "reg_write_path": ("symbol", "symbol"),
    "write_guarded_by_lock": ("symbol", "symbol", "symbol"),
}

OUTPUT_SCHEMA: dict[str, tuple[str, ...]] = {
    "cdc_crossing": ("symbol", "symbol", "symbol", "symbol"),
    "secret_taint": ("symbol", "symbol"),
    "cdc_multibit_violation": ("symbol", "symbol", "symbol", "symbol", "number"),
    "cdc_singlebit_violation": ("symbol", "symbol", "symbol", "symbol"),
    "async_reset_glitch_violation": ("symbol", "symbol", "symbol"),
    "key_exfiltration_violation": ("symbol", "symbol", "symbol"),
    "rare_trojan_trigger_violation": ("symbol", "symbol", "number", "number"),
    "missing_lock_bit_violation": ("symbol", "symbol", "symbol"),
    "hw_security_violation": ("symbol", "symbol", "symbol", "symbol"),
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


def load_hw_security_pack(path: Path = PACK_PATH) -> str:
    """Read the canonical stratified Soufflé 2.5 hardware security pack."""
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


def load_hw_facts_tsv(directory: Path | str) -> dict[str, list[list[Any]]]:
    """Load ``basanos.facts-v1`` hardware RTL TSV/``*.facts`` files from ``directory``."""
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


def _normalize_hw_facts(
    raw: Mapping[str, Sequence[Any]],
    *,
    min_trojan_fanin: int | None = None,
    min_trojan_rare_bits: int | None = None,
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
                    raise LogosError("INVALID_DOCUMENT", f"{rel}[{idx}] requires {arity} column(s), got {len(row)}")
                cells = row[:arity]
            else:
                raise LogosError("INVALID_DOCUMENT", f"{rel}[{idx}] must be a row of {arity} column(s)")
            rows.append([_coerce_cell(rel, idx, c, schema[c], cells[c]) for c in range(arity)])
        normalized[rel] = rows

    if min_trojan_fanin is not None or min_trojan_rare_bits is not None:
        mf = DEFAULT_MIN_TROJAN_FANIN if min_trojan_fanin is None else min_trojan_fanin
        mb = DEFAULT_MIN_TROJAN_RARE_BITS if min_trojan_rare_bits is None else min_trojan_rare_bits
        if isinstance(mf, bool) or not isinstance(mf, int) or mf < 1:
            raise LogosError("INVALID_DOCUMENT", "min_trojan_fanin must be a positive integer")
        if isinstance(mb, bool) or not isinstance(mb, int) or mb < 1:
            raise LogosError("INVALID_DOCUMENT", "min_trojan_rare_bits must be a positive integer")
        normalized["trojan_threshold"] = [[mf, mb]]
    elif not normalized["trojan_threshold"]:
        normalized["trojan_threshold"] = [[DEFAULT_MIN_TROJAN_FANIN, DEFAULT_MIN_TROJAN_RARE_BITS]]

    return normalized


def _run_native_souffle(
    pack_path: Path,
    facts: Mapping[str, list[list[Const]]],
    limits: Limits,
) -> Relations:
    with tempfile.TemporaryDirectory(prefix="logos-hw-souffle-") as tmp:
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


def evaluate_hw_security(
    facts: Mapping[str, Sequence[Any]] | Path | str,
    *,
    name: str = "hw_security_audit",
    min_trojan_fanin: int | None = None,
    min_trojan_rare_bits: int | None = None,
    run_souffle: bool = True,
    require_souffle: bool = False,
    fail_on_violation: bool = True,
    limits: Limits = Limits(),  # noqa: B008
) -> dict[str, Any]:
    """Evaluate ``pack-hw-security-v1.dl`` over ``hw_rtl`` facts with live Soufflé 2.5 parity.

    Detects ``SAB-HW-02`` (unsynchronized multi-bit/single-bit CDC & async-reset combinational
    glitches) and ``SAB-HW-04`` (secret key-to-debug/JTAG/UART/MMIO taint, rare-trigger trojan
    cones, and missing lock-bit enforcement). Returns ``REFUTED`` with a concrete counterexample
    when violations exist and ``fail_on_violation=True``.
    """
    loaded: Mapping[str, Sequence[Any]] = load_hw_facts_tsv(facts) if isinstance(facts, (Path, str)) else dict(facts)
    pack_source = load_hw_security_pack(PACK_PATH)
    pack_sha = file_digest(PACK_PATH)

    def _run() -> Outcome:
        normalized = _normalize_hw_facts(
            loaded,
            min_trojan_fanin=min_trojan_fanin,
            min_trojan_rare_bits=min_trojan_rare_bits,
        )
        total_facts = sum(len(rows) for rel, rows in normalized.items() if rel != "trojan_threshold")
        if total_facts == 0:
            raise LogosError(
                "VACUOUS_SPEC_ERROR",
                "no hw_rtl basanos.facts-v1 tables supplied; hardware security audit would be vacuous",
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

        cdc_multibit = [
            {
                "src": str(r[0]),
                "dst": str(r[1]),
                "src_clk": str(r[2]),
                "dst_clk": str(r[3]),
                "width": int(r[4]),
                "because": model.leaves("cdc_multibit_violation", r),
            }
            for r in model.rows("cdc_multibit_violation")
        ]
        cdc_singlebit = [
            {
                "src": str(r[0]),
                "dst": str(r[1]),
                "src_clk": str(r[2]),
                "dst_clk": str(r[3]),
                "because": model.leaves("cdc_singlebit_violation", r),
            }
            for r in model.rows("cdc_singlebit_violation")
        ]
        async_reset_glitches = [
            {
                "reg": str(r[0]),
                "rst_net": str(r[1]),
                "comb_src": str(r[2]),
                "because": model.leaves("async_reset_glitch_violation", r),
            }
            for r in model.rows("async_reset_glitch_violation")
        ]
        key_exfiltrations = [
            {
                "key": str(r[0]),
                "sink": str(r[1]),
                "port_kind": str(r[2]),
                "because": model.leaves("key_exfiltration_violation", r),
            }
            for r in model.rows("key_exfiltration_violation")
        ]
        rare_trojans = [
            {
                "trigger": str(r[0]),
                "target": str(r[1]),
                "fan_in": int(r[2]),
                "rare_cmp_bits": int(r[3]),
                "because": model.leaves("rare_trojan_trigger_violation", r),
            }
            for r in model.rows("rare_trojan_trigger_violation")
        ]
        missing_locks = [
            {
                "writer": str(r[0]),
                "reg": str(r[1]),
                "lock_bit": str(r[2]),
                "because": model.leaves("missing_lock_bit_violation", r),
            }
            for r in model.rows("missing_lock_bit_violation")
        ]
        violations = [
            {
                "rule_id": str(r[0]),
                "primary": str(r[1]),
                "secondary": str(r[2]),
                "detail": str(r[3]),
                "because": model.leaves("hw_security_violation", r),
            }
            for r in model.rows("hw_security_violation")
        ]

        sab_hw_02_count = len(cdc_multibit) + len(cdc_singlebit) + len(async_reset_glitches)
        sab_hw_04_count = len(key_exfiltrations) + len(rare_trojans) + len(missing_locks)

        if fail_on_violation:
            claims_list.append(
                claim(
                    "sab_hw_02_cdc_and_reset_clean",
                    REFUTED if sab_hw_02_count else BOUNDED,
                    f"{sab_hw_02_count} CDC/async-reset violation(s)" if sab_hw_02_count else "",
                )
            )
            claims_list.append(
                claim(
                    "sab_hw_04_noninterference_trojan_lock_clean",
                    REFUTED if sab_hw_04_count else BOUNDED,
                    f"{sab_hw_04_count} key-exfiltration/trojan/lock violation(s)" if sab_hw_04_count else "",
                )
            )
            if violations and counterexample is None:
                counterexample = trace(
                    name,
                    "hw_security_invariants",
                    "relation",
                    [(None, {
                        "violation_count": len(violations),
                        "first_violation": violations[0],
                        "sab_hw_02_count": sab_hw_02_count,
                        "sab_hw_04_count": sab_hw_04_count,
                    })],
                    source="logos-datalog+souffle" if souffle_verified else "logos-datalog",
                    minimal=True,
                )

        status = worst(claims_list)
        return Outcome(
            status,
            bounds={
                "facts": total_facts,
                "strata": len(strata),
                "souffle_verified": souffle_verified,
            },
            claims=claims_list,
            counterexample=counterexample,
            error=error if status == UNKNOWN else None,
            statistics={
                "rules": len(program.rules),
                "violations": len(violations),
                "cdc_multibit_violations": len(cdc_multibit),
                "cdc_singlebit_violations": len(cdc_singlebit),
                "async_reset_glitch_violations": len(async_reset_glitches),
                "key_exfiltration_violations": len(key_exfiltrations),
                "rare_trojan_trigger_violations": len(rare_trojans),
                "missing_lock_bit_violations": len(missing_locks),
            },
            result={
                "pack": PACK_PATH.name,
                "pack_sha256": pack_sha,
                "souffle_verified": souffle_verified,
                "clean": len(violations) == 0,
                "violations": violations,
                "cdc_multibit_violations": cdc_multibit,
                "cdc_singlebit_violations": cdc_singlebit,
                "async_reset_glitch_violations": async_reset_glitches,
                "key_exfiltration_violations": key_exfiltrations,
                "rare_trojan_trigger_violations": rare_trojans,
                "missing_lock_bit_violations": missing_locks,
                "derived": {rel: [list(r) for r in model.rows(rel)] for rel in OUTPUT_RELATIONS},
            },
        )

    souffle_dig = toolchain.entry_digest("souffle") if (run_souffle and toolchain.available("souffle")) else None
    backend_ver = f"{__version__}+{toolchain.lock()['souffle']['version']}" if run_souffle else __version__
    return issue(
        Subject(
            name,
            "datalog",
            {"tables": sorted(loaded.keys()), "fail_on_violation": fail_on_violation},
            files={PACK_PATH.name: pack_sha},
        ),
        Backend("logos-datalog+souffle" if run_souffle else "logos-datalog", backend_ver, souffle_dig, "in-process"),
        _run,
    )
