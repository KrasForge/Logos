"""The command `logos`. Exit codes: 0 verified, 1 refuted, 2 stale, 3 unknown, timed out, vacuous or not checkable."""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

from . import __version__, catalog, drift, toolchain
from .contracts import BINDING, RECEIPT, LogosError, load, validate
from .receipt import EXIT, EXIT_STALE, UNKNOWN

EXIT_UNKNOWN = EXIT[UNKNOWN]


def _upstreams(values: list[str]) -> dict[str, Path]:
    found = {}
    for value in values:
        name, _, path = value.partition("=")
        if not path or not Path(path).is_dir():
            raise LogosError("UPSTREAM_UNAVAILABLE", f"--upstream takes NAME=DIRECTORY, not {value}")
        found[name] = Path(path)
    return found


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

    def add(name: str, run: Any, text: str) -> argparse.ArgumentParser:
        command = commands.add_parser(name, help=text, description=text)
        command.set_defaults(run=run)
        command.add_argument("--json", action="store_true", help="print the whole result")
        return command

    c = add("drift", check_drift, "compare the files behind the proofs with their recorded digests")
    c.add_argument("--bindings", type=Path)
    c.add_argument("--root", type=Path, default=Path(), help="with --bindings: where the proof files are")
    c.add_argument("--upstream", action="append", default=[], metavar="NAME=DIRECTORY")
    c.add_argument("--receipt", action="append", type=Path, default=[])
    c.add_argument("--only", action="append", default=[], metavar="PROOF")
    c.add_argument("--rebind", action="store_true", help="accept the files as they are; look at the changes first")
    c = add("toolchain", tools, "show or install the pinned solvers")
    c.add_argument("action", choices=["status", "install"], nargs="?", default="status")
    c.add_argument("--only", action="append", choices=toolchain.DOWNLOADED)
    return top


def main(argv: list[str] | None = None) -> int:
    options = parser().parse_args(argv)
    try:
        result: int = options.run(options)
        return result
    except LogosError as error:
        print(f"{error.code}: {error}", file=sys.stderr)
        return EXIT_UNKNOWN


if __name__ == "__main__":
    sys.exit(main())
