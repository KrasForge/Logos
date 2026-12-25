"""Runs a solver with a time limit and a memory limit, without network where the system allows it."""

from __future__ import annotations

import contextlib
import json
import os
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from typing import Any

from .. import toolchain
from ..contracts import LogosError, data

KEPT = ("PATH", "HOME", "LANG", "LC_ALL", "JAVA_HOME", "TMPDIR")
MEGABYTE = 1 << 20
LONGEST_OUTPUT = 64 * MEGABYTE
#: Seconds: what most checks get, and what Lean, Apalache and the models in Python get.
USUAL, LONG = 60, 300


@dataclass(frozen=True)
class Limits:
    seconds: float = USUAL
    memory_mb: int = 4096


@dataclass(frozen=True)
class Finished:
    returncode: int
    stdout: str
    stderr: str


@cache
def sandbox() -> str:
    """``bwrap`` when it works here (it needs user namespaces), else only resource limits."""
    if os.environ.get("LOGOS_SANDBOX") == "rlimit" or not shutil.which("bwrap"):
        return "rlimit"
    probe = subprocess.run([*_confined(Path("/tmp")), "true"], capture_output=True)  # noqa: S108
    return "bwrap" if probe.returncode == 0 else "rlimit"


def _confined(work: Path, visible: Sequence[Path] = ()) -> list[str]:
    """Shows the solver its own files and its working directory, and nothing else: no home, no secrets, no network."""
    argv = ["bwrap", "--unshare-all", "--die-with-parent", "--new-session", "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp"]  # noqa: S108
    for name in ("bin", "sbin", "lib", "lib64"):
        path = Path("/") / name
        if path.is_symlink():
            argv += ["--symlink", str(path.readlink()), str(path)]
        elif path.exists():
            argv += ["--ro-bind", str(path), str(path)]
    shown = ["/usr", "/etc/alternatives", *map(str, Path("/etc").glob("java*")), "/etc/crypto-policies", "/etc/ld.so.cache", "/opt/java", toolchain.home(), sys.prefix, sys.base_prefix,
             Path(os.path.realpath(sys.executable)).parents[1], Path(__file__).parents[2], data("schemas"), data("toolchain.lock.json")]
    link = Path(sys.executable)
    while link.is_symlink():  # a virtual environment's python may go through several links
        link = link.parent / link.readlink()
        if len(link.parents) > 1:
            shown.append(link.parents[1])
    for source in dict.fromkeys(str(s) for s in [*shown, *visible]):
        argv += ["--ro-bind-try", source, source]
    return [*argv, "--bind", str(work), str(work), "--chdir", str(work)]


def run(command: Sequence[str | Path], work: Path, limits: Limits, *, env: Mapping[str, str] | None = None,
        address_space: bool = True, visible: Sequence[Path] = ()) -> Finished:
    """``address_space``: off for the JVM, which reserves far more than it uses and has its own limit.
    ``visible``: more directories that the solver may read."""
    work = work.resolve()
    argv = [str(part) for part in command]
    if sandbox() == "bwrap":
        argv = [*_confined(work, visible), *argv]
    environment = {k: v for k, v in os.environ.items() if k in KEPT} | {"TMPDIR": str(work)} | dict(env or {})

    def limit() -> None:
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        resource.setrlimit(resource.RLIMIT_FSIZE, (4096 * MEGABYTE, 4096 * MEGABYTE))
        if address_space:
            resource.setrlimit(resource.RLIMIT_AS, (limits.memory_mb * MEGABYTE,) * 2)

    with open(work / ".stdout", "w+b") as out, open(work / ".stderr", "w+b") as err:
        child = subprocess.Popen(argv, cwd=work, env=environment, stdin=subprocess.DEVNULL, stdout=out, stderr=err,
                                 start_new_session=True, preexec_fn=limit)  # noqa: PLW1509
        try:
            child.wait(limits.seconds)
        except subprocess.TimeoutExpired:
            raise LogosError("TIMEOUT", f"{Path(argv[0]).name}: no answer within {limits.seconds:g} s") from None
        finally:
            with contextlib.suppress(ProcessLookupError):
                os.killpg(child.pid, signal.SIGKILL)
            child.wait()
        texts = []
        for stream in (out, err):
            stream.seek(0)
            texts.append(stream.read(LONGEST_OUTPUT).decode("utf-8", "replace"))
    return Finished(child.returncode, texts[0], texts[1])


def run_python(module: str, payload: dict[str, Any], limits: Limits, *, prefix: str = "logos-py-",
               env: Mapping[str, str] | None = None, visible: Sequence[Path] = ()) -> dict[str, Any]:
    """Run ``python -I -m <module> <seconds> input.json`` in a sandboxed subprocess with timeout and RLIMIT_AS."""
    with tempfile.TemporaryDirectory(prefix=prefix) as directory:
        work = Path(directory)
        (work / "input.json").write_text(json.dumps(payload), encoding="utf-8")
        command = [sys.executable, "-I", "-m", module, str(limits.seconds), "input.json"]
        done = run(command, work, limits, env=env, visible=visible)
    try:
        answer: dict[str, Any] = json.loads(done.stdout)
    except ValueError:
        stderr = done.stderr[-2000:]
        if done.returncode in (-6, -9, -11) or "MemoryError" in stderr or "bad_alloc" in stderr:
            raise LogosError("MEMORY_LIMIT", f"{module}: exceeded memory limit ({limits.memory_mb} MB)") from None
        raise LogosError("SOLVER_ERROR", f"{module}: {stderr or f'exit code {done.returncode}'}") from None
    if "fatal" in answer:
        raise LogosError(*answer["fatal"])
    return answer
