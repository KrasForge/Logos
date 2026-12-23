"""Does a proof still speak about the code it was made for? Compares upstream files with ``logos.binding-v1``."""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping
from pathlib import Path, PurePosixPath
from typing import Any

from .contracts import BINDING, LogosError, file_digest, validate
from .receipt import genuine

FRESH, STALE, UNCHECKED = "FRESH", "STALE", "UNCHECKED"
#: (repository, path) -> digest, "" for a file that is gone, None for a repository nobody can look into
Upstream = Callable[[str, str], str | None]


def checkouts(roots: Mapping[str, Path]) -> Upstream:
    def look(repo: str, path: str) -> str | None:
        root = roots.get(repo)
        if root is None:
            return None
        file = root / path
        return file_digest(file) if file.is_file() else ""
    return look


def observed(digests: Mapping[str, Mapping[str, str]]) -> Upstream:
    """Digests somebody else took, for example Praxis of the snapshot it is about to promote."""
    return lambda repo, path: digests.get(repo, {}).get(path)


def report(bindings: dict[str, Any], root: Path, upstream: Upstream, receipts: Iterable[dict[str, Any]] = ()) -> dict[str, Any]:
    validate(bindings, BINDING)
    found = {b["id"]: _binding(b, root, upstream) for b in bindings["bindings"]}
    bound = {b["id"]: {PurePosixPath(p).name: d for p, d in b["proof"].items()} for b in bindings["bindings"]}
    linked = []
    for receipt in receipts:
        name = receipt["subject"]["id"]
        if name not in found:
            freshness, why = UNCHECKED, ["no binding names this proof"]
        elif not genuine(receipt):
            freshness, why = STALE, ["the receipt has been changed since it was issued"]
        elif receipt["subject"]["files"] != bound[name]:
            freshness, why = STALE, ["the receipt is about other proof files than the binding"]
        else:
            freshness, why = found[name]["freshness"], found[name]["changed"] + found[name]["unchecked"]
        linked.append({"receipt_id": receipt["receipt_id"], "binding": name, "status": receipt["status"], "freshness": freshness, "why": why})
    return {"freshness": _worst([x["freshness"] for x in [*found.values(), *linked]]), "bindings": list(found.values()), "receipts": linked}


def _worst(states: list[str]) -> str:
    return next((s for s in (STALE, UNCHECKED) if s in states), FRESH if states else UNCHECKED)


def _binding(binding: dict[str, Any], root: Path, upstream: Upstream) -> dict[str, Any]:
    changed, unchecked = [], []
    for path, digest in binding["proof"].items():
        if not (root / path).is_file() or file_digest(root / path) != digest:
            changed.append(path)
    for source in binding["upstream"]:
        for path, digest in source["files"].items():
            now = upstream(source["repo"], path)
            if now is None:
                unchecked.append(f"{source['repo']}:{path}")
            elif now != digest:
                changed.append(f"{source['repo']}:{path}")
    return {"id": binding["id"], "freshness": STALE if changed else UNCHECKED if unchecked else FRESH, "changed": changed, "unchecked": unchecked}


def rebind(bindings: dict[str, Any], root: Path, roots: Mapping[str, Path], commit: Callable[[Path], str], only: Iterable[str] = ()) -> dict[str, Any]:
    """Accept the files as they are now. To be done by whoever has looked at what changed, never automatically."""
    names, look = set(only), checkouts(roots)
    for binding in bindings["bindings"]:
        if names and binding["id"] not in names:
            continue
        binding["proof"] = {p: file_digest(root / p) for p in binding["proof"]}
        for source in binding["upstream"]:
            if source["repo"] not in roots:
                raise LogosError("UPSTREAM_UNAVAILABLE", f"no checkout of {source['repo']}")
            digests = {p: look(source["repo"], p) for p in source["files"]}
            if gone := [p for p, d in digests.items() if not d]:
                raise LogosError("UPSTREAM_UNAVAILABLE", f"{source['repo']} no longer has {', '.join(gone)}")
            source["files"], source["commit"] = digests, commit(roots[source["repo"]])
    return validate(bindings, BINDING)
