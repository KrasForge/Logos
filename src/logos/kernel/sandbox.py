"""Hermetic ``--unshare-net`` Bubblewrap sandbox & pinned late-2026 solver manifest (ADR-0021 LOGOS-222).

Wraps solver invocations inside rootless, network-disabled (``--unshare-net``) Bubblewrap
sandboxes and computes cryptographic ``solver_digests{}`` for every ``logos.receipt-v1``.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from typing import Any

import clingo
import z3

from .. import toolchain
from ..contracts import data, digest, file_digest
from ..runners import process
from ..runners.process import Finished, Limits

#: Canonical ADR-0021 late-2026 pinned solver toolchain specification.
PINNED_SOLVER_MANIFEST: dict[str, dict[str, Any]] = {
    "z3": {
        "version": "5.5.0",
        "plane": 3,
        "lane": "fast_or_heavy",
        "sandbox": "bwrap-unshare-net",
        "license": "MIT",
    },
    "bitwuzla": {
        "version": "0.11.1",
        "plane": 3,
        "lane": "heavy",
        "sandbox": "bwrap-unshare-net",
        "license": "MIT",
    },
    "highs": {
        "version": "1.16.1",
        "plane": 2,
        "lane": "fast_or_heavy",
        "sandbox": "bwrap-unshare-net",
        "license": "MIT",
    },
    "lean": {
        "version": "4.36.0",
        "plane": 4,
        "lane": "heavy",
        "sandbox": "bwrap-unshare-net",
        "license": "Apache-2.0",
        "companion": "lean4export",
        "standard_axioms": ["propext", "Classical.choice", "Quot.sound"],
    },
    "lean4export": {
        "version": "4.36.0",
        "plane": 4,
        "lane": "heavy",
        "sandbox": "bwrap-unshare-net",
        "license": "Apache-2.0",
    },
    "souffle": {
        "version": "2.5",
        "plane": 1,
        "lane": "fast",
        "sandbox": "bwrap-unshare-net",
        "license": "UPL-1.0",
    },
    "clingo": {
        "version": "5.7",
        "plane": 2,
        "lane": "fast_or_heavy",
        "sandbox": "bwrap-unshare-net",
        "license": "MIT",
    },
    "oss_cad_suite": {
        "version": "2026-12-24",
        "plane": 3,
        "lane": "heavy",
        "sandbox": "bwrap-unshare-net",
        "tools": ["sby", "eqy", "yosys", "smtbmc"],
    },
    "tlc": {
        "version": "1.7.4",
        "plane": 4,
        "lane": "heavy",
        "sandbox": "bwrap-unshare-net",
    },
    "apalache": {
        "version": "0.63.0",
        "plane": 4,
        "lane": "heavy",
        "sandbox": "bwrap-unshare-net",
    },
}


@dataclass(frozen=True)
class HermeticSandboxSpec:
    """Configuration for a hermetic ``--unshare-net`` Bubblewrap invocation."""

    unshare_net: bool = True
    unshare_all: bool = True
    die_with_parent: bool = True
    new_session: bool = True
    ro_paths: tuple[Path, ...] = ()


def build_bwrap_argv(
    command: Sequence[str | Path],
    work: Path,
    *,
    visible: Sequence[Path] = (),
    spec: HermeticSandboxSpec = HermeticSandboxSpec(),
) -> list[str]:
    """Build a rootless Bubblewrap command line enforcing ``--unshare-net`` isolation."""
    resolved_work = work.resolve()
    argv: list[str] = ["bwrap"]
    if spec.unshare_all:
        argv.append("--unshare-all")
    if spec.unshare_net:
        argv.append("--unshare-net")
    if spec.die_with_parent:
        argv.append("--die-with-parent")
    if spec.new_session:
        argv.append("--new-session")
    argv += ["--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp"]  # noqa: S108

    for root_name in ("bin", "sbin", "lib", "lib64"):
        root_path = Path("/") / root_name
        if root_path.is_symlink():
            argv += ["--symlink", str(root_path.readlink()), str(root_path)]
        elif root_path.exists():
            argv += ["--ro-bind", str(root_path), str(root_path)]

    shown: list[str | Path] = [
        "/usr",
        "/etc/alternatives",
        *Path("/etc").glob("java*"),
        "/etc/crypto-policies",
        "/etc/ld.so.cache",
        "/opt/java",
        toolchain.home(),
        sys.prefix,
        sys.base_prefix,
        Path(os.path.realpath(sys.executable)).parents[1],
        Path(__file__).parents[2],
        data("schemas"),
        data("packs"),
        data("toolchain.lock.json"),
        *spec.ro_paths,
        *visible,
    ]
    link = Path(sys.executable)
    while link.is_symlink():
        link = link.parent / link.readlink()
        if len(link.parents) > 1:
            shown.append(link.parents[1])

    for source in dict.fromkeys(str(s) for s in shown):
        argv += ["--ro-bind-try", source, source]

    argv += ["--bind", str(resolved_work), str(resolved_work), "--chdir", str(resolved_work)]
    argv += [str(part) for part in command]
    return argv


@cache
def bwrap_available() -> bool:
    """Return True when rootless ``bwrap --unshare-net`` executes successfully on this host."""
    if os.environ.get("LOGOS_SANDBOX") == "rlimit" or not shutil.which("bwrap"):
        return False
    probe = subprocess.run(
        build_bwrap_argv(["true"], Path("/tmp")),  # noqa: S108
        capture_output=True,
    )
    return probe.returncode == 0


def effective_sandbox_mode() -> str:
    """Return ``'bwrap'`` when hermetic ``--unshare-net`` Bubblewrap works, else ``'rlimit'``."""
    return "bwrap" if bwrap_available() else "rlimit"


def run_hermetic(
    command: Sequence[str | Path],
    work: Path,
    limits: Limits = Limits(),  # noqa: B008
    *,
    env: Mapping[str, str] | None = None,
    address_space: bool = True,
    visible: Sequence[Path] = (),
) -> Finished:
    """Run ``command`` inside hermetic ``--unshare-net`` Bubblewrap (or ``rlimit`` fallback)."""
    return process.run(command, work, limits, env=env, address_space=address_space, visible=visible)


def _python_pkg_digest(module: Any, name: str, version: str) -> str:
    mod_file = getattr(module, "__file__", None)
    if isinstance(mod_file, str) and Path(mod_file).is_file():
        return file_digest(Path(mod_file))
    return digest({"solver": name, "version": version})


def _binary_or_manifest_digest(name: str, binary_candidates: Sequence[str]) -> str:
    lock_data = toolchain.lock()
    if name in lock_data and "entry" in lock_data[name] and toolchain.available(name):
        return toolchain.entry_digest(name)
    for cand in binary_candidates:
        found = shutil.which(cand)
        if found and Path(found).is_file():
            return file_digest(Path(found))
    pin = lock_data.get(name) or PINNED_SOLVER_MANIFEST.get(name) or {"name": name}
    return digest({"solver": name, "manifest": pin})


@cache
def compute_solver_digests(solvers: tuple[str, ...] | None = None) -> dict[str, str]:
    """Compute deterministic cryptographic SHA-256 digests for pinned solver binaries/packages."""
    wanted = solvers or tuple(sorted(PINNED_SOLVER_MANIFEST.keys()))
    out: dict[str, str] = {}
    for name in wanted:
        if name == "z3":
            out[name] = _python_pkg_digest(z3, "z3", z3.get_version_string())
        elif name == "clingo":
            out[name] = _python_pkg_digest(clingo, "clingo", clingo.__version__)
        elif name == "bitwuzla":
            out[name] = _binary_or_manifest_digest("bitwuzla", ("bitwuzla",))
        elif name == "highs":
            out[name] = _binary_or_manifest_digest("highs", ("highs",))
        elif name == "oss_cad_suite":
            out[name] = _binary_or_manifest_digest("oss_cad_suite", ("sby", "eqy", "yosys"))
        elif name == "lean4export":
            out[name] = _binary_or_manifest_digest("lean4export", ("lean4export",))
        else:
            out[name] = _binary_or_manifest_digest(name, (name,))
    return out


def bindings_sha256(base: Path | None = None) -> str | None:
    """Return the SHA-256 digest of ``models/bindings.json`` if present."""
    candidates = [
        (base / "models/bindings.json") if base is not None else None,
        data("models") / "bindings.json",
    ]
    for path in candidates:
        if path is not None and path.is_file():
            return file_digest(path)
    return None
