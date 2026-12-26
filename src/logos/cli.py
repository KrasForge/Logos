"""The command `logos`. Exit codes: 0 verified, 1 refuted, 2 stale, 3 unknown, timed out, vacuous or not checkable."""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

from . import __version__, catalog, drift, kernel, lower, toolchain
from .contracts import BINDING, DATALOG, MODEL, OPT, RECEIPT, STEGANOS, LogosError, load, validate
from .counterexample import export
from .receipt import EXIT, EXIT_STALE, PASSING, REFUTED, UNKNOWN, UNSAT, UNSOUND_AXIOM_ERROR, VACUOUS_SPEC_ERROR
from .runners import lean as lean_runner
from .runners.process import Limits

EXIT_UNKNOWN = EXIT[UNKNOWN]


def _upstreams(values: list[str]) -> dict[str, Path]:
    found = {}
    for value in values:
        name, _, path = value.partition("=")
        if not path or not Path(path).is_dir():
            raise LogosError("UPSTREAM_UNAVAILABLE", f"--upstream takes NAME=DIRECTORY, not {value}")
        found[name] = Path(path)
    return found


def _show(receipt: dict[str, Any]) -> None:
    bounds = "" if receipt["bounds"] is None else " within " + ", ".join(f"{k} {v}" for k, v in receipt["bounds"].items())
    print(f"{receipt['status']}  {receipt['subject']['id']}{bounds}  ({receipt['backend']['name']} {receipt['backend']['version']}, {receipt['duration_ms']} ms)")
    for claim in receipt["claims"]:
        if claim["status"] not in PASSING:
            print(f"  {claim['status']}  {claim['name']}" + (f": {claim['detail']}" if claim.get("detail") else ""))
    if receipt["error"]:
        print(f"  {receipt['error']['code']}: {receipt['error']['message']}")
    if receipt["counterexample"]:
        print("  " + export.readable(receipt["counterexample"]).replace("\n", "\n  "))


def _finish(receipts: list[dict[str, Any]], options: argparse.Namespace) -> int:
    if options.receipts:
        options.receipts.mkdir(parents=True, exist_ok=True)
        for receipt in receipts:
            (options.receipts / f"{receipt['subject']['id']}.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    if options.json:
        print(json.dumps(receipts if len(receipts) != 1 else receipts[0], indent=2))
    else:
        for receipt in receipts:
            _show(receipt)
    statuses = {r["status"] for r in receipts}
    if REFUTED in statuses or UNSAT in statuses:
        return EXIT[REFUTED]
    if any(s in statuses for s in (UNKNOWN, VACUOUS_SPEC_ERROR, UNSOUND_AXIOM_ERROR)) or not receipts:
        return EXIT_UNKNOWN
    return 0


def _limits(options: argparse.Namespace) -> dict[str, Any]:
    if options.timeout is None:
        return {"memory_mb": options.memory_mb}
    return {"limits": Limits(options.timeout, options.memory_mb or Limits.memory_mb)}


def check(options: argparse.Namespace) -> int:
    limits = _limits(options)
    upstream = _upstreams(options.upstream)
    paths = list(options.files)
    if options.all:
        known = catalog.Catalog(upstream=upstream)
        paths += [known.path(name) for name in sorted(known.by_id)]
    if not paths:
        raise LogosError("INVALID_DOCUMENT", "name a file, or use --all")
    with ThreadPoolExecutor(max_workers=options.jobs) as pool:  # a solver takes a core and up to a few GB
        return _finish(list(pool.map(lambda p: catalog.check_file(p, backend=options.backend, length=options.length, cfg=options.cfg, upstream=upstream, **limits), paths)), options)


def document(options: argparse.Namespace) -> int:
    return _finish([catalog.check_document(load(options.file, options.contract), **_limits(options))], options)


def check_drift(options: argparse.Namespace) -> int:
    path = options.bindings or catalog.root() / "models/bindings.json"
    root, found, roots = path.resolve().parent.parent if options.bindings is None else options.root, load(path, BINDING), _upstreams(options.upstream)
    if options.rebind:
        def commit(checkout: Path) -> str:
            return subprocess.run(["git", "-C", checkout, "rev-parse", "HEAD"], capture_output=True, text=True, check=True).stdout.strip()
        path.write_text(json.dumps(drift.rebind(found, root, roots, commit, options.only), indent=2) + "\n", encoding="utf-8")
        print(f"{path} now binds the files as they are")
        return 0
    if options.only:
        found = {**found, "bindings": [b for b in found["bindings"] if b["id"] in options.only]}
    receipts = [validate(json.loads(p.read_text(encoding="utf-8")), RECEIPT) for p in options.receipt]
    report = drift.report(found, root, drift.checkouts(roots), receipts)
    if options.json:
        print(json.dumps(report, indent=2))
    else:
        for binding in report["bindings"]:
            print(f"{binding['freshness']}  {binding['id']}" + "".join(f"\n  changed    {c}" for c in binding["changed"]) + "".join(f"\n  unchecked  {c}" for c in binding["unchecked"]))
        for receipt in report["receipts"]:
            print(f"{receipt['freshness']}  receipt {receipt['receipt_id'][:19]} of {receipt['binding']}" + (f": {'; '.join(receipt['why'])}" if receipt["why"] else ""))
    return {drift.FRESH: 0, drift.STALE: EXIT_STALE}.get(report["freshness"], EXIT_UNKNOWN)


def trace(options: argparse.Namespace) -> int:
    try:
        document = json.loads(options.file.read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        raise LogosError("INVALID_DOCUMENT", f"{options.file}: {error}") from error
    text = export.export(document, options.to, minimize=options.shrink)
    if options.output:
        options.output.write_text(text, encoding="utf-8")
    else:
        print(text.rstrip("\n"))
    return 0


def emit(options: argparse.Namespace) -> int:
    model = load(options.file, MODEL)
    receipt = lower.glossa.emit_model(
        model,
        target=options.target,
        require_proof=not getattr(options, "skip_proof_gate", False),
        mode=options.mode,
        master_seed=options.seed,
        trajectories=options.trajectories,
    )
    emitted = receipt["result"]["emitted"]
    if options.target == "chora":
        text = json.dumps(emitted["chora_model"], indent=2) + "\n"
    elif options.target == "both":
        text = json.dumps({"chora_model": emitted["chora_model"], "rust_guards": emitted["rust_guards"]}, indent=2) + "\n"
    elif options.json:
        text = json.dumps(emitted, indent=2) + "\n"
    else:
        text = str(emitted["code"])
    if options.output:
        options.output.write_text(text, encoding="utf-8")
    else:
        print(text.rstrip("\n"))
    return 0


def check_arch_cmd(options: argparse.Namespace) -> int:
    if options.all_repos:
        verdict = kernel.check_arch_all_repos(
            options.manifest,
            workspace_root=options.workspace_root,
            use_aot=not options.no_aot,
        )
    else:
        if options.facts is None:
            raise LogosError("INVALID_DOCUMENT", "check-arch requires --facts unless --all-repos is set")
        facts_path: Path = options.facts
        facts: Any
        if facts_path.is_dir():
            facts = facts_path
        else:
            try:
                facts = json.loads(facts_path.read_text(encoding="utf-8"))
            except (OSError, ValueError) as error:
                raise LogosError("INVALID_DOCUMENT", f"{facts_path}: {error}") from error
        verdict = kernel.check_arch(options.pack, facts, use_aot=not options.no_aot)
    if options.json:
        print(json.dumps(verdict, indent=2))
    else:
        print(f"{verdict['status']}  {verdict['pack_id']}  ({verdict['engine']}, {verdict['wall_ms']} ms)")
        for v in verdict["violations"]:
            print(f"  {v['rule_id']} [{v['severity']}] {v['subject_id']} ({v['file']}:{v['line']}): {v['message']}")
    return 0 if verdict["status"] == "CLEAN" else 1 if verdict["status"] == "VIOLATION" else EXIT_UNKNOWN


def check_lean_cmd(options: argparse.Namespace) -> int:
    modules = lean_runner.gather(options.file)
    lim_kwargs = _limits(options)
    if "limits" in lim_kwargs:
        receipt = kernel.check_lean_proof(options.file.stem, modules, limits=lim_kwargs["limits"])
    elif lim_kwargs.get("memory_mb") is not None:
        receipt = kernel.check_lean_proof(options.file.stem, modules, limits=Limits(300, lim_kwargs["memory_mb"]))
    else:
        receipt = kernel.check_lean_proof(options.file.stem, modules)
    return _finish([receipt], options)


def emit_rdl_cmd(options: argparse.Namespace) -> int:
    raw_text = options.file.read_text(encoding="utf-8")
    rdl_input: Any
    if options.file.suffix == ".json":
        try:
            rdl_input = json.loads(raw_text)
        except ValueError as error:
            raise LogosError("INVALID_DOCUMENT", f"{options.file}: {error}") from error
    else:
        rdl_input = raw_text
    receipt = lower.rdl.emit_rdl(rdl_input)
    res = receipt["result"]
    if options.output_dir:
        options.output_dir.mkdir(parents=True, exist_ok=True)
        base = res["addrmap"].lower()
        (options.output_dir / f"{base}_csr.sv").write_text(res["sv_csr"], encoding="utf-8")
        (options.output_dir / f"{base}_pac.rs").write_text(res["rust_pac"], encoding="utf-8")
        (options.output_dir / f"{base}_csr.h").write_text(res["c_hdr"], encoding="utf-8")
    if options.json or not options.output_dir:
        print(json.dumps(receipt, indent=2))
    else:
        print(f"{receipt['status']}  {res['addrmap']}  systemrdl_sha256={res['systemrdl_sha256']}")
    return 0 if receipt["status"] in PASSING else EXIT_UNKNOWN


def serve(options: argparse.Namespace) -> int:
    from .mcp import server  # needs the extra "server"

    return server.main(options.arguments)


def tools(options: argparse.Namespace) -> int:
    if options.action == "install":
        toolchain.install(tuple(options.only or toolchain.DOWNLOADED))
    state = catalog.ready()
    for name, there in state.items():
        print(f"{'ready  ' if there else 'missing'}  {name} {toolchain.lock()[name]['version']}")
    return 0 if all(state.values()) else EXIT_UNKNOWN


def parser() -> argparse.ArgumentParser:
    top = argparse.ArgumentParser(prog="logos", description=__doc__)
    top.add_argument("--version", action="version", version=__version__)
    commands = top.add_subparsers(dest="command", required=True)

    def add(name: str, run: Any, text: str, solver: bool = False) -> argparse.ArgumentParser:
        command = commands.add_parser(name, help=text, description=text)
        command.set_defaults(run=run)
        command.add_argument("--json", action="store_true", help="print the whole result")
        if solver:
            command.add_argument("--timeout", type=float, help="seconds; the default depends on the engine")
            command.add_argument("--memory-mb", type=int, help="for each solver process; the default is 4096")
            command.add_argument("--receipts", type=Path, metavar="DIRECTORY", help="also write the receipts there")
        return command

    c = add("check", check, "check specifications, proofs, models and policies", solver=True)
    c.add_argument("files", nargs="*", type=Path, help=".tla, .lean, .smt2, a JSON contract, or a model in models/*.py")
    c.add_argument("--all", action="store_true", help="every proof in models/bindings.json")
    c.add_argument("--backend", choices=["logos", "tlc", "apalache"], help="the default is tlc for .tla and logos for logos.model-v1")
    c.add_argument("--length", type=int, default=10, help="Apalache: longest run")
    c.add_argument("--cfg", type=Path)
    c.add_argument("--upstream", action="append", default=[], metavar="NAME=DIRECTORY")
    c.add_argument("--jobs", type=int, default=2)
    for name, contract, text in (
        ("solve-opt", OPT, "solve a logos.opt-problem-v1"),
        ("check-datalog", DATALOG, "check rules against their golden result"),
        ("check-steganos", STEGANOS, "verify TEE quotes, zkTLS/ZK receipts and TLP selective disclosure"),
    ):
        c = add(name, document, text, solver=True)
        c.add_argument("file", type=Path)
        c.set_defaults(contract=contract)
    c = add("drift", check_drift, "compare the files behind the proofs with their recorded digests")
    c.add_argument("--bindings", type=Path)
    c.add_argument("--root", type=Path, default=Path(), help="with --bindings: where the proof files are")
    c.add_argument("--upstream", action="append", default=[], metavar="NAME=DIRECTORY")
    c.add_argument("--receipt", action="append", type=Path, default=[])
    c.add_argument("--only", action="append", default=[], metavar="PROOF")
    c.add_argument("--rebind", action="store_true", help="accept the files as they are; look at the changes first")
    c = add("trace", trace, "turn a counterexample into something else")
    c.add_argument("file", type=Path, help="a counterexample, or a receipt with one")
    c.add_argument("--to", choices=sorted(export.FORMATS), default="text")
    c.add_argument("--shrink", action="store_true", help="remove redundant cycles from the trace before exporting")
    c.add_argument("--output", type=Path)
    c = add("emit", emit, "lower a verified logos.model-v1 into rust, c, wasm, or chora (Folded Glossa)")
    c.add_argument("file", type=Path, help="a logos.model-v1 JSON file")
    c.add_argument("--target", choices=["rust", "c", "wasm", "chora", "both"], default="chora")
    c.add_argument("--mode", choices=["discrete_step", "boundary_hunt"], default="discrete_step")
    c.add_argument("--seed", type=int, default=20261225)
    c.add_argument("--trajectories", type=int, default=256)
    c.add_argument("--skip-proof-gate", action="store_true", help="skip pre-emit proof gate (not recommended)")
    c.add_argument("--output", type=Path)
    c = add("emit-rdl", emit_rdl_cmd, "lower SystemRDL / IP-XACT into matching SV CSR + Rust PAC + C header (Folded Glossa)")
    c.add_argument("file", type=Path, help="a .rdl or register-map .json file")
    c.add_argument("--output-dir", type=Path, help="write generated .sv, .rs, and .h files here")
    c = add("check-arch", check_arch_cmd, "run AOT Souffle architectural firewall pack (logos.arch_verdict-v1)")
    c.add_argument("--pack", default="pack-modulo-custody-v1", help="canonical pack id or .dl path")
    c.add_argument("--facts", type=Path, help="JSON facts file or TSV facts directory")
    c.add_argument("--all-repos", action="store_true", help="audit all 10 Aristoteles repos against arch_aristoteles_v1")
    c.add_argument("--manifest", type=Path, help="Oikos host manifest JSON (oikos.host_manifest-v1.json)")
    c.add_argument("--workspace-root", type=Path, help="root directory containing Aristoteles repositories")
    c.add_argument("--no-aot", action="store_true", help="bypass cached AOT binary and use parity evaluator")
    c = add("check-lean", check_lean_cmd, "audit Lean 4.36.0+ proofs against strict standard-axiom whitelist", solver=True)
    c.add_argument("file", type=Path, help="a .lean file")
    c = add("toolchain", tools, "show or install the pinned solvers")
    c.add_argument("action", choices=["status", "install"], nargs="?", default="status")
    c.add_argument("--only", action="append", choices=toolchain.DOWNLOADED)
    c = commands.add_parser("serve", help="the MCP server; see `logos serve --help`", add_help=False)
    c.set_defaults(run=serve)
    return top


def main(argv: list[str] | None = None) -> int:
    options, rest = parser().parse_known_args(argv)
    if options.command == "serve":
        options.arguments = rest
    elif rest:
        parser().error(f"unrecognized arguments: {' '.join(rest)}")
    try:
        result: int = options.run(options)
        return result
    except LogosError as error:
        print(f"{error.code}: {error}", file=sys.stderr)
        return EXIT_UNKNOWN


if __name__ == "__main__":
    sys.exit(main())
