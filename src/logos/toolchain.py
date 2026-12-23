"""Finds the pinned solvers, and installs them: every download is checked against toolchain.lock.json."""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from pathlib import Path
from typing import Any

from .contracts import LogosError, data, file_digest

DOWNLOADED = ("tlc", "apalache", "lean", "souffle", "opa")


@cache
def lock() -> dict[str, Any]:
    found: dict[str, Any] = json.loads(data("toolchain.lock.json").read_text(encoding="utf-8"))
    return found


def home() -> Path:
    default = Path(os.environ.get("XDG_DATA_HOME") or Path.home() / ".local/share") / "logos/toolchain"
    return Path(os.environ.get("LOGOS_TOOLCHAIN") or default)


def directory(tool: str) -> Path:
    return home() / f"{tool}-{lock()[tool]['version']}"


def find(tool: str) -> Path:
    """The pinned tool. One from PATH would have a version nobody knows, so it is not used."""
    entry: Path = directory(tool) / lock()[tool]["entry"]
    if not entry.exists():
        raise LogosError("TOOL_UNAVAILABLE", f"{tool} {lock()[tool]['version']} is not installed: run `logos toolchain install`")
    return entry


def available(tool: str) -> bool:
    if "entry" not in lock()[tool]:
        return True
    entry: Path = directory(tool) / lock()[tool]["entry"]
    return entry.exists()


@cache
def entry_digest(tool: str) -> str:
    return file_digest(find(tool))


def install(tools: tuple[str, ...] = DOWNLOADED) -> None:
    wanted = [t for t in tools if not available(t)]
    with ThreadPoolExecutor(max_workers=len(DOWNLOADED)) as pool:
        for tool in pool.map(_install, wanted):
            print(f"installed {tool} {lock()[tool]['version']}", file=sys.stderr)


def _install(tool: str) -> str:
    pin, target = lock()[tool], directory(tool)
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target.parent) as work:
        archive, unpacked = Path(work) / pin["url"].rsplit("/", 1)[1], Path(work) / "unpacked"
        unpacked.mkdir()
        _download(pin["url"], archive, pin["sha256"])
        if archive.name.endswith((".tgz", ".tar.zst")):
            subprocess.run(["tar", "-xf", archive, "-C", unpacked], check=True)
        elif archive.suffix == ".deb":
            subprocess.run(["ar", "x", archive.absolute()], cwd=work, check=True)
            subprocess.run(["tar", "-xf", next(Path(work).glob("data.tar.*")), "-C", unpacked], check=True)
        else:
            shutil.move(archive, unpacked / pin["entry"])
            (unpacked / pin["entry"]).chmod(0o755)
        if not (unpacked / pin["entry"]).exists():
            raise LogosError("TOOL_UNAVAILABLE", f"{pin['url']} has no {pin['entry']}")
        shutil.rmtree(target, ignore_errors=True)
        unpacked.rename(target)
    return tool


def _download(url: str, target: Path, sha256: str) -> None:
    seen = hashlib.sha256()
    with urllib.request.urlopen(url, timeout=60) as source, open(target, "wb") as out:  # noqa: S310 - https, from the lock
        while block := source.read(1 << 20):
            seen.update(block)
            out.write(block)
    if seen.hexdigest() != sha256:
        raise LogosError("TOOL_DIGEST_MISMATCH", f"{url} has the digest {seen.hexdigest()}, not {sha256}")
