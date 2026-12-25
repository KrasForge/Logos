"""CHORA-230 Pure-Core Header & Compiler-Flag Firewall (ADR-0017).

Scans a C++17 source tree (``src/core/``, ``src/shell/``, ``CMakeLists.txt``) into TSV facts,
evaluates stratified Soufflé 2.5 ``arch_chora.dl`` alongside the deterministic Python Datalog
evaluator, enforces 100% parity between both engines, and emits a ``logos.receipt-v1`` with
exact ``(file, line, header|flag)`` violation tuples.
"""

from __future__ import annotations

import csv
import posixpath
import re
import shutil
import tempfile
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Any

from .. import __version__, toolchain
from ..arch import ARCH_CHORA_DL
from ..contracts import LogosError, file_digest
from ..counterexample import trace
from ..receipt import BOUNDED, REFUTED, UNKNOWN, Backend, Outcome, Subject, claim, issue, worst
from ..runners import process
from ..runners.datalog import Const, Program, Relations, Row, solve
from ..runners.process import Limits

PACK_PATH = ARCH_CHORA_DL

FORBIDDEN_HEADERS: tuple[tuple[str, str], ...] = (
    ("<fstream>", "io"),
    ("<filesystem>", "filesystem"),
    ("<iostream>", "io"),
    ("<chrono>", "wall_clock"),
    ("<sys/socket.h>", "network"),
    ("<pthread.h>", "threading"),
    ("<unistd.h>", "posix"),
    ("<cstdio>", "io"),
    ("<netinet/in.h>", "network"),
    ("<arpa/inet.h>", "network"),
    ("<thread>", "threading"),
    ("<mutex>", "threading"),
)

FORBIDDEN_HEADER_SET: frozenset[str] = frozenset(h for h, _ in FORBIDDEN_HEADERS)

FORBIDDEN_FLAGS: tuple[tuple[str, str], ...] = (
    ("-ffast-math", "non_deterministic_fp"),
    ("-Ofast", "non_deterministic_fp"),
    ("-funsafe-math-optimizations", "non_deterministic_fp"),
    ("-ffp-contract=fast", "fp_contraction_enabled"),
    ("-ffp-contract=on", "fp_contraction_enabled"),
)

FORBIDDEN_FLAG_SET: frozenset[str] = frozenset(f for f, _ in FORBIDDEN_FLAGS)

CPP_EXTENSIONS: frozenset[str] = frozenset({
    ".c",
    ".cc",
    ".cpp",
    ".cxx",
    ".h",
    ".hh",
    ".hpp",
    ".hxx",
    ".inl",
})

IGNORED_DIRS: frozenset[str] = frozenset({
    ".git",
    "build",
    "cmake-build-debug",
    "cmake-build-release",
    ".venv",
    "__pycache__",
})

EDB_SCHEMA: dict[str, tuple[str, ...]] = {
    "core_unit": ("symbol",),
    "shell_unit": ("symbol",),
    "unit_include": ("symbol", "number", "symbol"),
    "local_include_edge": ("symbol", "number", "symbol"),
    "forbidden_header": ("symbol", "symbol"),
    "core_compile_flag": ("symbol", "number", "symbol"),
    "forbidden_flag": ("symbol", "symbol"),
}

OUTPUT_SCHEMA: dict[str, tuple[str, ...]] = {
    "forbidden_header_violation": ("symbol", "number", "symbol", "symbol"),
    "transitive_header_violation": ("symbol", "number", "symbol", "symbol"),
    "core_shell_boundary_violation": ("symbol", "number", "symbol"),
    "forbidden_flag_violation": ("symbol", "number", "symbol", "symbol"),
    "clean_core_unit": ("symbol",),
    "arch_chora_violation": ("symbol", "symbol", "number", "symbol"),
}

OUTPUT_RELATIONS: tuple[str, ...] = tuple(OUTPUT_SCHEMA.keys())

_INCLUDE_RE = re.compile(r'^\s*#\s*include\s*([<"])([^>"]+)[>"]')
_CMAKE_CMD_START_RE = re.compile(r"^\s*([A-Za-z_][A-Za-z0-9_]*)\s*\((.*)$")
_FLAG_TOKEN_RE = re.compile(r"(?<![A-Za-z0-9_])(-[A-Za-z][A-Za-z0-9_=+.-]*)")
_TARGET_SCOPED_CMAKE_CMDS = frozenset({
    "target_compile_options",
    "target_link_options",
    "set_target_properties",
})


def load_arch_chora_pack(path: Path = PACK_PATH) -> str:
    """Read the canonical stratified Soufflé 2.5 ``arch_chora.dl`` program."""
    return path.read_text(encoding="utf-8")


def _souffle_dl_to_python_rules(source: str) -> str:
    kept: list[str] = []
    for raw_line in source.splitlines():
        stripped = raw_line.strip()
        if not stripped or stripped.startswith("//"):
            continue
        if stripped.startswith((".decl", ".input", ".output", ".type", ".pragma")):
            continue
        kept.append(re.sub(r"//[^\n]*$", "", raw_line))
    return "\n".join(kept)


def _strip_cpp_comments(source: str) -> str:
    """Strip C/C++ ``//`` and ``/* ... */`` comments while preserving exact 1-based line numbers."""
    out: list[str] = []
    i, n = 0, len(source)
    in_str: str | None = None
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if in_str is not None:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == in_str:
                in_str = None
            i += 1
            continue
        if ch == "/" and nxt == "/":
            i += 2
            while i < n and source[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "*":
            i += 2
            while i < n:
                if source[i] == "*" and i + 1 < n and source[i + 1] == "/":
                    i += 2
                    break
                if source[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if ch in ('"', "'"):
            in_str = ch
            out.append(ch)
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _strip_cmake_comment(line: str) -> str:
    in_quote = False
    for idx, ch in enumerate(line):
        if ch == '"' and (idx == 0 or line[idx - 1] != "\\"):
            in_quote = not in_quote
        elif ch == "#" and not in_quote:
            return line[:idx]
    return line


def _is_shell_only_target(target_name: str) -> bool:
    low = target_name.strip().strip('"').lower()
    if not low or "core" in low:
        return False
    return any(tok in low for tok in ("shell", "mcp", "cli", "test", "bench"))


def _scan_cmake_flags(rel_path: str, text: str, *, force_core_scope: bool) -> list[list[Const]]:
    """Extract ``core_compile_flag(file, line, flag)`` tuples from a ``CMakeLists.txt`` file."""
    rows: list[list[Const]] = []
    seen: set[tuple[str, int, str]] = set()
    active_cmd: str | None = None
    active_target: str | None = None
    paren_depth = 0

    for line_no, raw_line in enumerate(text.splitlines(), start=1):
        code = _strip_cmake_comment(raw_line)
        if not code.strip():
            continue

        if active_cmd is None:
            m = _CMAKE_CMD_START_RE.match(code)
            if m:
                active_cmd = m.group(1).lower()
                rest = m.group(2)
                paren_depth = 1 + rest.count("(") - rest.count(")")
                active_target = None
                if active_cmd in _TARGET_SCOPED_CMAKE_CMDS:
                    tokens = rest.replace(")", " ").split()
                    if tokens:
                        active_target = tokens[0]
            else:
                rest = code
        else:
            rest = code
            if active_cmd in _TARGET_SCOPED_CMAKE_CMDS and active_target is None:
                tokens = rest.replace(")", " ").split()
                if tokens:
                    active_target = tokens[0]
            paren_depth += code.count("(") - code.count(")")

        skip_line = (
            not force_core_scope
            and active_cmd in _TARGET_SCOPED_CMAKE_CMDS
            and active_target is not None
            and _is_shell_only_target(active_target)
        )

        if not skip_line:
            for fm in _FLAG_TOKEN_RE.finditer(code):
                flag = fm.group(1)
                key = (rel_path, line_no, flag)
                if key not in seen:
                    seen.add(key)
                    rows.append([rel_path, line_no, flag])

        if active_cmd is not None and paren_depth <= 0:
            active_cmd = None
            active_target = None
            paren_depth = 0

    return rows


def _resolve_local_include(
    src_rel: str,
    raw_target: str,
    known_files: frozenset[str],
    core_prefix: str,
    shell_prefix: str,
) -> str | None:
    clean = raw_target.strip().replace("\\", "/")
    src_dir = posixpath.dirname(src_rel)
    candidates = [
        posixpath.normpath(posixpath.join(src_dir, clean)),
        posixpath.normpath(posixpath.join(core_prefix, clean)),
        posixpath.normpath(posixpath.join("src", clean)),
        posixpath.normpath(clean),
    ]
    for cand in candidates:
        if cand in known_files:
            return cand
    # Even if the shell header isn't materialized in a minimal synthetic tree, detect explicit shell includes
    for cand in candidates:
        if cand == shell_prefix or cand.startswith(shell_prefix + "/"):
            return cand
    return None


def scan_chora_sources(
    sources: Mapping[str, str],
    *,
    core_rel: str = "src/core",
    shell_rel: str = "src/shell",
) -> dict[str, list[list[Const]]]:
    """Scan an in-memory ``{relative_path: content}`` C++ + CMake tree into ``arch_chora.dl`` EDB facts."""
    core_prefix = core_rel.strip("/").replace("\\", "/")
    shell_prefix = shell_rel.strip("/").replace("\\", "/")

    normalized_sources: dict[str, str] = {}
    for raw_path, content in sources.items():
        if not isinstance(raw_path, str) or not isinstance(content, str):
            raise LogosError("INVALID_DOCUMENT", "sources must map string file paths to string file contents")
        rel = posixpath.normpath(raw_path.replace("\\", "/").lstrip("./"))
        normalized_sources[rel] = content

    known_files = frozenset(normalized_sources.keys())

    facts: dict[str, list[list[Const]]] = {rel: [] for rel in EDB_SCHEMA}
    facts["forbidden_header"] = [[hdr, cat] for hdr, cat in FORBIDDEN_HEADERS]
    facts["forbidden_flag"] = [[flag, reason] for flag, reason in FORBIDDEN_FLAGS]

    core_units: set[str] = set()
    shell_units: set[str] = set()

    for rel, content in sorted(normalized_sources.items()):
        p = Path(rel)
        base = p.name
        if base == "CMakeLists.txt" or p.suffix == ".cmake":
            force_core = rel.startswith(core_prefix + "/")
            facts["core_compile_flag"].extend(_scan_cmake_flags(rel, content, force_core_scope=force_core))
            continue

        if p.suffix.lower() not in CPP_EXTENSIONS:
            continue

        if rel.startswith(core_prefix + "/"):
            core_units.add(rel)
        elif rel.startswith(shell_prefix + "/"):
            shell_units.add(rel)

        stripped = _strip_cpp_comments(content)
        for line_no, line in enumerate(stripped.splitlines(), start=1):
            match = _INCLUDE_RE.match(line)
            if not match:
                continue
            delim, raw_hdr = match.group(1), match.group(2).strip()
            if delim == "<":
                facts["unit_include"].append([rel, line_no, f"<{raw_hdr}>"])
            else:
                angle_form = f"<{raw_hdr}>"
                if angle_form in FORBIDDEN_HEADER_SET:
                    facts["unit_include"].append([rel, line_no, angle_form])
                resolved = _resolve_local_include(rel, raw_hdr, known_files, core_prefix, shell_prefix)
                if resolved is not None:
                    facts["local_include_edge"].append([rel, line_no, resolved])
                    if resolved.startswith(shell_prefix + "/"):
                        shell_units.add(resolved)

    facts["core_unit"] = [[u] for u in sorted(core_units)]
    facts["shell_unit"] = [[u] for u in sorted(shell_units)]
    return facts


def scan_chora_tree(
    repo_root: Path | str,
    *,
    core_rel: str = "src/core",
    shell_rel: str = "src/shell",
) -> dict[str, list[list[Const]]]:
    """Scan a C++ source directory + ``CMakeLists.txt`` on disk into ``arch_chora.dl`` EDB facts."""
    root = Path(repo_root)
    if not root.is_dir():
        raise LogosError("INVALID_DOCUMENT", f"Chora source directory does not exist: {root}")

    sources: dict[str, str] = {}
    for path in sorted(root.rglob("*")):
        if not path.is_file():
            continue
        rel_parts = path.relative_to(root).parts
        if any(part in IGNORED_DIRS for part in rel_parts):
            continue
        if path.name == "CMakeLists.txt" or path.suffix == ".cmake" or path.suffix.lower() in CPP_EXTENSIONS:
            rel_posix = "/".join(rel_parts)
            sources[rel_posix] = path.read_text(encoding="utf-8", errors="replace")

    return scan_chora_sources(sources, core_rel=core_rel, shell_rel=shell_rel)


def write_facts_tsv(
    facts: Mapping[str, Sequence[Sequence[Const]]],
    facts_dir: Path,
) -> dict[str, Path]:
    """Write EDB relations to ``<relation>.facts`` TSV files for Soufflé 2.5."""
    facts_dir.mkdir(parents=True, exist_ok=True)
    written: dict[str, Path] = {}
    for rel in EDB_SCHEMA:
        out_path = facts_dir / f"{rel}.facts"
        with open(out_path, "w", encoding="utf-8", newline="") as stream:
            writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
            for row in facts.get(rel, ()):
                writer.writerow([str(cell) for cell in row])
        written[rel] = out_path
    return written


def _find_souffle_binary() -> Path | None:
    if toolchain.available("souffle"):
        return toolchain.find("souffle")
    found = shutil.which("souffle")
    return Path(found) if found else None


def _run_native_souffle(
    pack_path: Path,
    facts: Mapping[str, Sequence[Sequence[Const]]],
    limits: Limits,
    souffle_bin: Path,
) -> Relations:
    with tempfile.TemporaryDirectory(prefix="logos-arch-chora-souffle-") as tmp:
        work = Path(tmp)
        facts_dir = work / "facts"
        out_dir = work / "out"
        write_facts_tsv(facts, facts_dir)
        out_dir.mkdir(parents=True, exist_ok=True)

        done = process.run(
            [souffle_bin, "--no-preprocessor", "-w", "-F", facts_dir, "-D", out_dir, pack_path],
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


def _normalize_facts(raw_facts: Mapping[str, Any]) -> dict[str, list[list[Const]]]:
    facts: dict[str, list[list[Const]]] = {rel: [] for rel in EDB_SCHEMA}
    for rel, schema in EDB_SCHEMA.items():
        if rel in raw_facts:
            rows = raw_facts[rel]
            if not isinstance(rows, Sequence) or isinstance(rows, (str, bytes)):
                raise LogosError("INVALID_DOCUMENT", f"fact relation {rel!r} must be a list of tuples")
            for idx, row in enumerate(rows):
                if not isinstance(row, Sequence) or isinstance(row, (str, bytes)) or len(row) != len(schema):
                    raise LogosError(
                        "INVALID_DOCUMENT",
                        f"fact relation {rel}[{idx}] must have arity {len(schema)}",
                    )
                converted: list[Const] = []
                for col_idx, (val, col_type) in enumerate(zip(row, schema, strict=True)):
                    if col_type == "number":
                        if isinstance(val, bool) or not isinstance(val, int):
                            raise LogosError("INVALID_DOCUMENT", f"{rel}[{idx}][{col_idx}] must be an int")
                        converted.append(int(val))
                    else:
                        if not isinstance(val, str):
                            raise LogosError("INVALID_DOCUMENT", f"{rel}[{idx}][{col_idx}] must be a string")
                        converted.append(val)
                facts[rel].append(converted)

    if not facts["forbidden_header"]:
        facts["forbidden_header"] = [[h, c] for h, c in FORBIDDEN_HEADERS]
    if not facts["forbidden_flag"]:
        facts["forbidden_flag"] = [[f, r] for f, r in FORBIDDEN_FLAGS]
    return facts


def check_chora_arch_firewall(
    source: Path | str | Mapping[str, Any],
    *,
    name: str = "chora_arch_firewall",
    core_rel: str = "src/core",
    shell_rel: str = "src/shell",
    run_souffle: bool = True,
    require_souffle: bool = False,
    facts_out_dir: Path | str | None = None,
    limits: Limits = Limits(),  # noqa: B008
) -> dict[str, Any]:
    """Evaluate ``arch_chora.dl`` (CHORA-230) over a C++ tree, inline source map, or EDB facts.

    Runs the deterministic Python stratified Datalog evaluator AND live Soufflé 2.5 when available,
    asserting 100% parity between both evaluators, and emits a validated ``logos.receipt-v1`` with
    exact ``(file, line, header|flag)`` violation tuples.
    """
    pack_source = load_arch_chora_pack(PACK_PATH)
    pack_sha = file_digest(PACK_PATH)
    souffle_bin = _find_souffle_binary() if run_souffle else None

    def _run() -> Outcome:
        if isinstance(source, (str, Path)):
            facts = scan_chora_tree(source, core_rel=core_rel, shell_rel=shell_rel)
            input_kind = "directory"
        elif isinstance(source, Mapping):
            if any(k in EDB_SCHEMA for k in source) and all(
                not isinstance(v, str) for v in source.values()
            ):
                facts = _normalize_facts(source)
                input_kind = "facts"
            else:
                facts = scan_chora_sources(source, core_rel=core_rel, shell_rel=shell_rel)
                input_kind = "sources"
        else:
            raise LogosError("INVALID_DOCUMENT", "source must be a directory path, file-content map, or EDB facts map")

        if not facts["core_unit"] and not facts["core_compile_flag"]:
            raise LogosError(
                "VACUOUS_SPEC_ERROR",
                f"no translation units found under {core_rel!r} and no core compiler flags found; firewall check would be vacuous",
            )

        tsv_dir = Path(facts_out_dir) if facts_out_dir is not None else None
        if tsv_dir is not None:
            write_facts_tsv(facts, tsv_dir)

        py_rules = _souffle_dl_to_python_rules(pack_source)
        program = Program.read(py_rules, facts)
        strata = program.strata()
        model = solve(program)

        py_derived: Relations = {rel: set(model.relations.get(rel, set())) for rel in OUTPUT_RELATIONS}
        claims_list: list[dict[str, Any]] = [claim("stratified_arch_chora_evaluation", BOUNDED)]
        souffle_verified = False
        parity_ok = True
        counterexample = None
        error: tuple[str, str] | None = None

        if run_souffle:
            if souffle_bin is not None:
                souffle_derived = _run_native_souffle(
                    PACK_PATH,
                    facts,
                    limits,
                    souffle_bin,
                )
                souffle_verified = True
                mismatches = [rel for rel in OUTPUT_RELATIONS if souffle_derived.get(rel, set()) != py_derived[rel]]
                if mismatches:
                    parity_ok = False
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
                parity_ok = False
                claims_list.append(claim("souffle_parity", UNKNOWN, "TOOL_UNAVAILABLE: souffle is not installed"))
                error = ("TOOL_UNAVAILABLE", "souffle 2.5 binary is not installed")

        header_violations = [
            {
                "file": str(r[0]),
                "line": int(r[1]),
                "header": str(r[2]),
                "category": str(r[3]),
                "because": model.leaves("forbidden_header_violation", r),
            }
            for r in model.rows("forbidden_header_violation")
        ]
        transitive_violations = [
            {
                "file": str(r[0]),
                "line": int(r[1]),
                "via_file": str(r[2]),
                "header": str(r[3]),
                "because": model.leaves("transitive_header_violation", r),
            }
            for r in model.rows("transitive_header_violation")
        ]
        shell_boundary_violations = [
            {
                "file": str(r[0]),
                "line": int(r[1]),
                "target_file": str(r[2]),
                "because": model.leaves("core_shell_boundary_violation", r),
            }
            for r in model.rows("core_shell_boundary_violation")
        ]
        flag_violations = [
            {
                "file": str(r[0]),
                "line": int(r[1]),
                "flag": str(r[2]),
                "reason": str(r[3]),
                "because": model.leaves("forbidden_flag_violation", r),
            }
            for r in model.rows("forbidden_flag_violation")
        ]
        violations = [
            {
                "kind": str(r[0]),
                "file": str(r[1]),
                "line": int(r[2]),
                "detail": str(r[3]),
            }
            for r in model.rows("arch_chora_violation")
        ]
        clean_core_units = [str(r[0]) for r in model.rows("clean_core_unit")]

        hdr_bad = len(header_violations) + len(transitive_violations) + len(shell_boundary_violations)
        flag_bad = len(flag_violations)

        claims_list.extend([
            claim(
                "chora_inv_02_pure_core_headers",
                REFUTED if hdr_bad else BOUNDED,
                f"{hdr_bad} forbidden or shell-boundary header include(s)" if hdr_bad else "",
            ),
            claim(
                "chora_inv_02_deterministic_fp_flags",
                REFUTED if flag_bad else BOUNDED,
                f"{flag_bad} forbidden non-deterministic FP compiler flag(s)" if flag_bad else "",
            ),
        ])

        if violations and counterexample is None:
            counterexample = trace(
                name,
                "chora_230_pure_core_firewall",
                "relation",
                [(None, {
                    "violation_count": len(violations),
                    "first_violation": violations[0],
                    "violations": violations[:20],
                })],
                source="logos-datalog+souffle" if souffle_verified else "logos-datalog",
                minimal=True,
            )

        status = worst(claims_list)
        clean = len(violations) == 0 and parity_ok and status == BOUNDED
        return Outcome(
            status,
            bounds={
                "core_units_checked": len(facts["core_unit"]),
                "compile_flags_checked": len(facts["core_compile_flag"]),
                "strata": len(strata),
                "souffle_verified": souffle_verified,
            },
            claims=claims_list,
            counterexample=counterexample,
            error=error if status == UNKNOWN else None,
            statistics={
                "input_kind": input_kind,
                "rules": len(program.rules),
                "core_units": len(facts["core_unit"]),
                "shell_units": len(facts["shell_unit"]),
                "includes_scanned": len(facts["unit_include"]),
                "compile_flags_scanned": len(facts["core_compile_flag"]),
                "violations": len(violations),
            },
            result={
                "verdict": "PASS" if clean else ("UNKNOWN" if status == UNKNOWN else "REFUTED"),
                "clean": clean,
                "pack": PACK_PATH.name,
                "pack_sha256": pack_sha,
                "souffle_verified": souffle_verified,
                "python_souffle_parity": parity_ok,
                "violations": violations,
                "header_violations": header_violations,
                "transitive_header_violations": transitive_violations,
                "shell_boundary_violations": shell_boundary_violations,
                "flag_violations": flag_violations,
                "clean_core_units": clean_core_units,
                "derived": {rel: [list(r) for r in model.rows(rel)] for rel in OUTPUT_RELATIONS},
            },
        )

    souffle_dig = file_digest(souffle_bin) if souffle_bin is not None else None
    backend_ver = f"{__version__}+{toolchain.lock()['souffle']['version']}" if souffle_bin is not None else __version__
    subject_content: Any = str(source) if isinstance(source, (str, Path)) else {
        "keys": sorted(source.keys()) if isinstance(source, Mapping) else [],
        "core_rel": core_rel,
    }
    return issue(
        Subject(name, "datalog", subject_content, files={PACK_PATH.name: pack_sha}),
        Backend("logos-datalog+souffle" if souffle_bin is not None else "logos-datalog", backend_ver, souffle_dig, "in-process"),
        _run,
    )
