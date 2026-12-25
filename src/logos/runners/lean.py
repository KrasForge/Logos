"""Lean 4: builds a proof, checks it again with Lean's independent checker, and lists what it rests on."""

from __future__ import annotations

import json
import os
import re
import tempfile
from pathlib import Path
from typing import Any

from .. import toolchain
from ..contracts import LogosError, digest
from ..counterexample import trace
from ..receipt import PROVEN, REFUTED, UNKNOWN, Backend, Outcome, Subject, claim, issue
from . import process
from .process import Limits

#: What Lean's own library is built on. ``sorryAx``, ``Lean.trustCompiler`` and anything self-made are not in here.
ACCEPTED = frozenset({"propext", "Classical.choice", "Quot.sound"})
#: Modules that come with Lean. Any other import has to be given or live in a pre-built library cache.
SHIPPED = ("Init", "Std", "Lean")
_IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+?)\s*$", re.M)
_NAME = re.compile(r"[A-Za-z_]\w*(\.[A-Za-z_]\w*)*")


def mathlib_paths() -> list[Path]:
    """Pre-built Lean library ``.olean`` cache directories (``LOGOS_MATHLIB`` or ``$LOGOS_TOOLCHAIN/mathlib/lib/lean``)."""
    raw = os.environ.get("LOGOS_MATHLIB")
    candidates = [Path(p) for p in raw.split(os.pathsep) if p] if raw else [toolchain.home() / "mathlib" / "lib" / "lean", toolchain.home() / "mathlib"]
    found: list[Path] = []
    for path in candidates:
        resolved = path.resolve()
        if resolved.is_dir() and resolved not in found:
            found.append(resolved)
    return found


def _library_roots(libs: list[Path] | None = None) -> set[str]:
    """Top-level Lean namespaces provided by Lean itself or pre-built ``.olean`` caches."""
    roots = set(SHIPPED)
    for directory in libs if libs is not None else mathlib_paths():
        for entry in directory.iterdir():
            if entry.suffix == ".olean":
                roots.add(entry.stem)
            elif entry.is_dir() and any(entry.rglob("*.olean")):
                roots.add(entry.name)
    return roots


def mathlib_available() -> bool:
    """Whether pre-built Mathlib ``.olean`` caches are present in the configured Lean library path."""
    return "Mathlib" in _library_roots()


def _imports(source: str, roots: set[str] | None = None) -> list[str]:
    known = roots if roots is not None else _library_roots()
    plain = re.sub(r"/-.*?-/", " ", source, flags=re.S)
    return [n for line in _IMPORT.findall(re.sub(r"--.*", "", plain)) for n in line.split() if n.split(".")[0] not in known]


def gather(path: Path) -> dict[str, str]:
    """The module and all it imports from beside it."""
    found, todo = {}, [path.stem]
    while todo:
        name = todo.pop()
        file = path.parent / (name.replace(".", "/") + ".lean")
        if not _NAME.fullmatch(name) or not file.is_file():
            raise LogosError("INVALID_DOCUMENT", f"there is no module {name} beside {path.name}")
        found[name] = file.read_text(encoding="utf-8")
        todo += [n for n in _imports(found[name]) if n not in found]
    return found


def _ordered(modules: dict[str, str], roots: set[str] | None = None) -> list[str]:
    done: list[str] = []

    def visit(name: str, above: tuple[str, ...]) -> None:
        if name in above or name not in modules:
            raise LogosError("INVALID_DOCUMENT", f"the import of {name} {'is circular' if name in above else 'is missing'}")
        if name not in done:
            for needed in _imports(modules[name], roots):
                visit(needed, (*above, name))
            done.append(name)

    for name in modules:
        visit(name, ())
    return done


def run_file(path: Path, limits: Limits = Limits(process.LONG)) -> dict[str, Any]:  # noqa: B008
    return run(path.stem, gather(path), limits)


def run(main: str, modules: dict[str, str], limits: Limits = Limits(process.LONG), *, foreign: bool = False) -> dict[str, Any]:  # noqa: B008
    """``foreign``: the text comes from a client. Lean runs what it reads, so this needs the real sandbox."""
    files = {name.replace(".", "/") + ".lean": digest(text.encode()) for name, text in sorted(modules.items())}
    backend = Backend("lean", toolchain.lock()["lean"]["version"], toolchain.entry_digest("lean") if toolchain.available("lean") else None, process.sandbox())

    def go() -> Outcome:
        if foreign and process.sandbox() != "bwrap":
            raise LogosError("SANDBOX_REQUIRED", "Lean text from a client is only run in a sandbox, and there is none here")
        return check(main, modules, limits)

    return issue(Subject(main, "lean", main, files), backend, go)


def check(main: str, modules: dict[str, str], limits: Limits) -> Outcome:
    if main not in modules or any(not _NAME.fullmatch(n) or n.split(".")[0] in SHIPPED for n in modules):
        raise LogosError("INVALID_DOCUMENT", "the module names are not usable")
    lean = toolchain.find("lean")
    libs = mathlib_paths()
    roots = _library_roots(libs)
    order = _ordered(modules, roots)
    with tempfile.TemporaryDirectory(prefix="logos-lean-") as directory:
        work = Path(directory).resolve()
        lean_path = os.pathsep.join([str(work), *map(str, libs)])
        env = {"LEAN_PATH": lean_path, "HOME": str(work), "PATH": f"{lean.parent}:/usr/bin:/bin"}

        def call(*command: str | Path) -> process.Finished:
            # Lean maps its library into memory, so a limit on the address space would hit that first.
            return process.run(command, work, limits, env=env, address_space=False, visible=libs)

        for name in order:
            source = work / (name.replace(".", "/") + ".lean")
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_text(modules[name], encoding="utf-8")
            built = call(lean, f"--memory={limits.memory_mb}", "-o", source.with_suffix(".olean"), source.relative_to(work))
            if built.returncode != 0 or not source.with_suffix(".olean").exists():
                raise LogosError("PROOF_REJECTED", f"{name}: {(built.stdout + built.stderr)[-3000:]}")
        again = call(lean.with_name("leanchecker"), *order)
        if again.returncode != 0:
            raise LogosError("PROOF_REJECTED", f"leanchecker: {(again.stdout + again.stderr)[-2000:]}")
        for file in work.rglob("*.lean"):  # what follows reads only compiled files
            os.unlink(file)
        script = work / "LogosAxioms.lean"
        script.write_text((Path(__file__).parents[1] / "audit/Axioms.lean").read_text(encoding="utf-8"), encoding="utf-8")
        listed = call(lean, "--run", script, *order)
    try:
        audit = json.loads(listed.stdout)
    except ValueError:
        raise LogosError("SOLVER_ERROR", f"the axiom audit failed: {(listed.stdout + listed.stderr)[-2000:]}") from None
    rests = {entry["name"]: sorted(set(entry["axioms"]) - ACCEPTED) for entry in audit["rests"]}
    unproven = {name: axioms for name, axioms in sorted(rests.items()) if axioms}
    statistics = {"modules": len(order), "theorems": len(audit["theorems"])}
    if unproven:
        name = min(unproven, key=lambda n: (len(unproven[n]), n))
        run = trace(main, "rests_on_accepted_axioms", "witness", [(None, {"constant": name, "axioms": unproven[name]})], source="lean")
        return Outcome(REFUTED, claims=[claim("rests_on_accepted_axioms", REFUTED, "; ".join(f"{n}: {', '.join(a)}" for n, a in unproven.items())[:2000])],
                       counterexample=run, error=("UNPROVEN_AXIOM", f"{len(unproven)} constants rest on axioms that are not accepted"), statistics=statistics)
    if not audit["theorems"]:
        return Outcome(UNKNOWN, error=("VACUOUS_SPEC_ERROR", "there is no theorem in here"), statistics=statistics)
    return Outcome(PROVEN, claims=[claim(name, PROVEN) for name in sorted(audit["theorems"])], statistics=statistics)
