"""Design-model vacuity checks and multi-language attack-graph mitigation cutsets (BASANOS-225).

Builds on ``logos.runners.statemachine`` for exhaustive lifecycle verification with strict vacuity
detection (``VACUOUS_SPEC_ERROR``) and on ``logos.runners.optimize`` (Clingo) with a deterministic
exact hitting-set fallback for minimal chokepoint remediation sets across polyglot attack graphs.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Mapping, Sequence
from typing import Any

from .. import __version__
from ..contracts import MODEL, OPT, LogosError, validate
from ..counterexample import trace
from ..receipt import BOUNDED, REFUTED, UNKNOWN, Backend, Outcome, Subject, claim, issue, worst
from ..runners import optimize, statemachine
from ..runners.process import Limits

VACUOUS_SPEC_ERROR = statemachine.VACUOUS


def _prune_subsumed(sets: Sequence[frozenset[str]]) -> list[frozenset[str]]:
    minimal: list[frozenset[str]] = []
    for candidate in sorted(set(sets), key=lambda s: (len(s), sorted(s))):
        if not any(existing <= candidate for existing in minimal):
            minimal.append(candidate)
    return minimal


def _exact_hitting_set_fallback(paths: list[set[str]]) -> list[str]:
    """Deterministic exact minimum hitting-set solver matching Clingo's lexicographic tie-breaking.

    Among all minimum-cardinality hitting sets, picks the lexicographically first subset in sorted
    candidate order (identical to ``logos.runners.optimize._first``).
    """
    if not paths:
        return []
    reduced = _prune_subsumed([frozenset(p) for p in paths])
    candidates = sorted(set().union(*reduced))
    cand_index = {c: i for i, c in enumerate(candidates)}
    # Pre-encode paths as bitmasks of candidate indices for fast branch-and-bound.
    path_masks = [sum(1 << cand_index[e] for e in p) for p in reduced]
    n_cands = len(candidates)

    def _lower_bound(uncovered: list[int]) -> int:
        # Size of a greedy maximal disjoint packing is a sound lower bound on hitting set size.
        used = 0
        count = 0
        for mask in uncovered:
            if (mask & used) == 0:
                used |= mask
                count += 1
        return count

    def _search(idx: int, remaining_k: int, uncovered: list[int], chosen: list[int]) -> list[int] | None:
        if not uncovered:
            return list(chosen)
        if remaining_k == 0 or idx >= n_cands:
            return None
        if _lower_bound(uncovered) > remaining_k:
            return None
        # Verify remaining candidates can still cover every uncovered path.
        avail_mask = ((1 << n_cands) - 1) ^ ((1 << idx) - 1)
        if any((mask & avail_mask) == 0 for mask in uncovered):
            return None
        bit = 1 << idx
        # Include candidate idx first so the first solution found at size k is lexicographically first.
        still = [mask for mask in uncovered if (mask & bit) == 0]
        if len(still) < len(uncovered):
            chosen.append(idx)
            found = _search(idx + 1, remaining_k - 1, still, chosen)
            if found is not None:
                return found
            chosen.pop()
        return _search(idx + 1, remaining_k, uncovered, chosen)

    # Iterative deepening on hitting-set size k = lb..len(reduced)
    lb = max(1, _lower_bound(path_masks))
    for k in range(lb, len(candidates) + 1):
        found = _search(0, k, path_masks, [])
        if found is not None:
            return [candidates[i] for i in found]
    raise LogosError("SOLVER_ERROR", "exact hitting-set fallback failed to find a cover")


def _greedy_hitting_set(paths: list[set[str]]) -> list[str]:
    chosen: list[str] = []
    remaining = list(paths)
    while remaining:
        counts = Counter(e for path in remaining for e in path)
        best = max(counts, key=lambda e: (counts[e], e))
        chosen.append(best)
        remaining = [p for p in remaining if best not in p]
    return sorted(chosen)


def detect_vacuous_spec(
    model: Mapping[str, Any],
    *,
    require_target_reachable: bool = True,
    require_non_tautological: bool = True,
    require_properties: bool = True,
) -> list[dict[str, str]]:
    """Inspect a ``logos.model-v1`` lifecycle/design model for vacuity pathologies.

    Returns a list of ``{"kind": ..., "message": ...}`` vacuity defects (empty if non-vacuous).
    """
    validated = validate(dict(model), MODEL)
    graph, compiler = statemachine.explore(validated)
    reasons: list[dict[str, str]] = []

    if not graph.initial:
        reasons.append({"kind": "unreachable_initial", "message": "no state satisfies init, so every property would hold"})
        return reasons

    if not graph.transitions:
        reasons.append({"kind": "no_transitions", "message": "no action is ever enabled, so nothing was checked"})
        return reasons

    if require_non_tautological:
        has_state_change = any(
            dest != src for src, outs in graph.edges.items() for _, dest in outs
        )
        if not has_state_change:
            reasons.append({
                "kind": "tautological_transitions",
                "message": "every enabled transition is a tautological self-loop; state never progresses beyond init",
            })

    if require_target_reachable and "terminal" in validated and validated["terminal"] is not False:
        terminal_fn = compiler.predicate(validated["terminal"])
        if graph.exhaustive and not any(terminal_fn(s) for s in graph.parent):
            reasons.append({
                "kind": "unreachable_target",
                "message": "declared terminal/target predicate is unreachable from all initial states",
            })

    if require_properties and not validated.get("properties"):
        reasons.append({
            "kind": "empty_properties",
            "message": "model declares no properties to verify",
        })

    for prop in validated.get("properties", []):
        if prop["kind"] == "can_reach":
            from_fn = compiler.predicate(prop["from"])
            if not any(from_fn(s) for s in graph.parent):
                reasons.append({
                    "kind": "unreachable_premise",
                    "message": f"property {prop['name']!r}: no reachable state satisfies `from`",
                })
        elif require_target_reachable and prop["kind"] == "reachable" and graph.exhaustive:
            expr_fn = compiler.predicate(prop["expr"])
            if not any(expr_fn(s) for s in graph.parent):
                reasons.append({
                    "kind": "unreachable_target",
                    "message": f"reachable target property {prop['name']!r} is unreachable from all initial states",
                })

    return reasons


def check_design_model(
    model: Mapping[str, Any],
    *,
    require_target_reachable: bool = True,
    require_non_tautological: bool = True,
    require_properties: bool = True,
    limits: Limits = Limits(),  # noqa: B008
) -> dict[str, Any]:
    """Verify a lifecycle/design model and fail closed with ``VACUOUS_SPEC_ERROR`` on vacuous specs."""
    validated = validate(dict(model), MODEL)

    def _run() -> Outcome:
        reasons = detect_vacuous_spec(
            validated,
            require_target_reachable=require_target_reachable,
            require_non_tautological=require_non_tautological,
            require_properties=require_properties,
        )
        if reasons:
            summary = "; ".join(f"{r['kind']}: {r['message']}" for r in reasons)
            return Outcome(
                UNKNOWN,
                claims=[claim(f"non_vacuous:{r['kind']}", UNKNOWN, r["message"]) for r in reasons],
                error=(VACUOUS_SPEC_ERROR, summary),
                result={"vacuous": True, "vacuity_reasons": reasons},
            )
        checked = statemachine.run(validated, limits=limits)
        err_dict = checked.get("error")
        error = (str(err_dict["code"]), str(err_dict["message"])) if isinstance(err_dict, Mapping) else None
        return Outcome(
            checked["status"],
            bounds=checked["bounds"],
            claims=checked["claims"],
            counterexample=checked["counterexample"],
            error=error,
            statistics=checked.get("statistics") or {},
            result={"vacuous": False, "vacuity_reasons": [], "inner_receipt_id": checked["receipt_id"]},
        )

    return issue(
        Subject(validated["name"], "model", validated),
        Backend("logos-design-model", __version__, None, "in-process"),
        _run,
    )


def _extract_attack_graph_paths(
    graph: Mapping[str, Any],
    *,
    max_paths: int = optimize.MOST_ITEMS,
) -> tuple[list[dict[str, Any]], set[str], dict[str, list[str]]]:
    """Extract simple entrypoint->target attack paths and their mitigation sets from a polyglot attack graph."""
    languages: set[str] = set()
    mitigation_langs: dict[str, set[str]] = {}

    # Case 1: explicit paths already provided (optionally annotated with languages)
    if "paths" in graph:
        raw_paths = graph["paths"]
        if not isinstance(raw_paths, list):
            raise LogosError("INVALID_DOCUMENT", "paths must be a list")
        out_paths: list[dict[str, Any]] = []
        for idx, entry in enumerate(raw_paths):
            if not isinstance(entry, Mapping):
                raise LogosError("INVALID_DOCUMENT", f"paths[{idx}] must be an object")
            pid = entry.get("id")
            if not isinstance(pid, str) or not pid:
                raise LogosError("INVALID_DOCUMENT", f"paths[{idx}].id must be a non-empty string")
            elems = entry.get("elements")
            if not isinstance(elems, list) or any(not isinstance(e, str) or not e for e in elems):
                raise LogosError("INVALID_DOCUMENT", f"paths[{idx}].elements must be a list of non-empty strings")
            path_langs: list[str] = []
            if isinstance(entry.get("language"), str) and entry["language"]:
                path_langs.append(entry["language"])
            if isinstance(entry.get("languages"), list):
                path_langs.extend(str(lang) for lang in entry["languages"] if isinstance(lang, str) and lang)
            for lang in path_langs:
                languages.add(lang)
                for elem in elems:
                    mitigation_langs.setdefault(elem, set()).add(lang)
            out_paths.append({"id": pid, "elements": sorted(set(elems))})
        return out_paths, languages, {k: sorted(v) for k, v in sorted(mitigation_langs.items())}

    # Case 2: graph representation (entrypoints, targets, edges, optional nodes)
    entrypoints = graph.get("entrypoints")
    targets = graph.get("targets")
    edges = graph.get("edges")
    if not isinstance(entrypoints, list) or not isinstance(targets, list) or not isinstance(edges, list):
        raise LogosError("INVALID_DOCUMENT", "attack graph must provide either `paths` or (`entrypoints`, `targets`, `edges`)")

    node_mitigations: dict[str, set[str]] = {}
    node_lang: dict[str, str] = {}
    raw_nodes = graph.get("nodes", [])
    if isinstance(raw_nodes, Mapping):
        for nid, meta in raw_nodes.items():
            if isinstance(meta, Mapping):
                node_lang_val = meta.get("language")
                if isinstance(node_lang_val, str) and node_lang_val:
                    node_lang[str(nid)] = node_lang_val
                    languages.add(node_lang_val)
                mits = meta.get("mitigations", [])
                if isinstance(mits, list):
                    for m in mits:
                        if isinstance(m, str) and m:
                            node_mitigations.setdefault(str(nid), set()).add(m)
                            if str(nid) in node_lang:
                                mitigation_langs.setdefault(m, set()).add(node_lang[str(nid)])
    elif isinstance(raw_nodes, list):
        for idx, node in enumerate(raw_nodes):
            if not isinstance(node, Mapping):
                raise LogosError("INVALID_DOCUMENT", f"nodes[{idx}] must have a non-empty string id")
            raw_nid = node.get("id")
            if not isinstance(raw_nid, str) or not raw_nid:
                raise LogosError("INVALID_DOCUMENT", f"nodes[{idx}] must have a non-empty string id")
            nid = raw_nid
            raw_lang = node.get("language")
            if isinstance(raw_lang, str) and raw_lang:
                node_lang[nid] = raw_lang
                languages.add(raw_lang)
            mits = node.get("mitigations", [])
            if isinstance(mits, list):
                for m in mits:
                    if isinstance(m, str) and m:
                        node_mitigations.setdefault(nid, set()).add(m)
                        if nid in node_lang:
                            mitigation_langs.setdefault(m, set()).add(node_lang[nid])

    adj: dict[str, list[tuple[str, tuple[str, ...]]]] = {}
    for idx, edge in enumerate(edges):
        if not isinstance(edge, Mapping):
            raise LogosError("INVALID_DOCUMENT", f"edges[{idx}] must be an object")
        src = edge.get("source")
        dst = edge.get("target")
        if not isinstance(src, str) or not src or not isinstance(dst, str) or not dst:
            raise LogosError("INVALID_DOCUMENT", f"edges[{idx}] requires non-empty string source and target")
        raw_mits = edge.get("mitigations", [])
        if raw_mits is None:
            raw_mits = []
        if not isinstance(raw_mits, list) or any(not isinstance(m, str) or not m for m in raw_mits):
            raise LogosError("INVALID_DOCUMENT", f"edges[{idx}].mitigations must be a list of non-empty strings")
        raw_edge_lang = edge.get("language")
        if isinstance(raw_edge_lang, str) and raw_edge_lang:
            languages.add(raw_edge_lang)
            for m in raw_mits:
                mitigation_langs.setdefault(m, set()).add(raw_edge_lang)
        adj.setdefault(src, []).append((dst, tuple(raw_mits)))

    target_set = {str(t) for t in targets}
    raw_mit_sets: list[frozenset[str]] = []

    def _dfs(node: str, visited: set[str], collected: set[str]) -> None:
        if len(raw_mit_sets) > max_paths * 4:
            raise LogosError("INVALID_DOCUMENT", f"attack graph exceeds path expansion limit ({max_paths})")
        if node in target_set:
            raw_mit_sets.append(frozenset(collected))
            return
        for nxt, edge_mits in adj.get(node, ()):
            if nxt in visited:
                continue
            visited.add(nxt)
            next_collected = collected | set(edge_mits) | node_mitigations.get(nxt, set())
            _dfs(nxt, visited, next_collected)
            visited.remove(nxt)

    for entry in entrypoints:
        entry_id = str(entry)
        _dfs(entry_id, {entry_id}, set(node_mitigations.get(entry_id, set())))

    pruned = _prune_subsumed(raw_mit_sets)
    if len(pruned) > max_paths:
        raise LogosError("INVALID_DOCUMENT", f"more than {max_paths} minimal attack paths")
    paths_out = [{"id": f"attack_path_{i + 1:04d}", "elements": sorted(s)} for i, s in enumerate(sorted(pruned, key=lambda s: (len(s), sorted(s))))]
    return paths_out, languages, {k: sorted(v) for k, v in sorted(mitigation_langs.items())}


def _solve_cutset_fallback(
    name: str,
    paths_doc: list[dict[str, Any]],
    *,
    exact_limit: int | None,
    languages: list[str],
    mitigation_languages: dict[str, list[str]],
) -> Outcome:
    paths = [(p["id"], set(p["elements"])) for p in paths_doc]
    open_paths = [pid for pid, elems in paths if not elems]
    closed = [elems for _, elems in paths if elems]
    candidates = sorted(set().union(*closed)) if closed else []
    if not closed:
        picked, method = [], "trivial"
    elif exact_limit is not None and len(candidates) > exact_limit:
        picked, method = _greedy_hitting_set(closed), "greedy"
    else:
        picked, method = _exact_hitting_set_fallback(closed), "exact_fallback"
    if not all(path & set(picked) for path in closed):
        raise LogosError("SOLVER_ERROR", "exact fallback cutset does not cover every attack path")
    exact = method != "greedy"
    bounds: dict[str, Any] = {
        "paths": len(paths_doc),
        "candidates": len(candidates),
        "method": method,
        "max_items": optimize.MOST_ITEMS,
        **({"exact_limit": exact_limit} if exact_limit is not None else {}),
    }
    claims = [
        claim("cuts_every_path", REFUTED if open_paths else BOUNDED),
        claim("no_smaller_set", BOUNDED if exact else UNKNOWN, "" if exact else "greedy"),
    ]
    status = worst(claims)
    run = (
        trace(name, "cuts_every_path", "witness", [(None, {"path": open_paths[0], "elements": []})], source="exact_fallback", minimal=True)
        if open_paths
        else None
    )
    return Outcome(
        status,
        bounds=bounds,
        claims=claims,
        counterexample=run,
        error=("INCONCLUSIVE", "the set cuts every path, but a smaller one may exist") if status == UNKNOWN else None,
        result={
            "picked": picked,
            "optimal": exact,
            "method": method,
            "uncuttable": open_paths,
            "languages": languages,
            "attack_paths_count": len(paths_doc),
            "mitigation_languages": mitigation_languages,
        },
    )


def mitigation_cutset(
    attack_graph: Mapping[str, Any],
    *,
    name: str | None = None,
    exact_limit: int | None = None,
    use_clingo: bool = True,
    limits: Limits = Limits(),  # noqa: B008
) -> dict[str, Any]:
    """Compute a minimal chokepoint remediation set over a multi-language attack graph.

    Uses Clingo (``logos.runners.optimize``) by default and falls back cleanly to a deterministic
    exact hitting-set solver if Clingo is unavailable.
    """
    problem_name = name or (attack_graph.get("name") if isinstance(attack_graph.get("name"), str) else None) or "mitigation_cutset"
    limit = exact_limit if exact_limit is not None else attack_graph.get("exact_limit")
    if limit is not None and (isinstance(limit, bool) or not isinstance(limit, int) or limit < 0):
        raise LogosError("INVALID_DOCUMENT", "exact_limit must be a non-negative integer")

    def _run() -> Outcome:
        paths_doc, lang_set, mit_langs = _extract_attack_graph_paths(attack_graph)
        languages = sorted(lang_set)
        problem: dict[str, Any] = {
            "contract": OPT,
            "name": problem_name,
            "kind": "cutset",
            "paths": paths_doc,
            **({"exact_limit": limit} if limit is not None else {}),
        }
        validate(problem, OPT)

        if use_clingo:
            try:
                clingo_receipt = optimize.run(problem, limits=limits)
                err_dict = clingo_receipt.get("error")
                err_code = err_dict.get("code") if isinstance(err_dict, Mapping) else None
                if err_code not in ("SOLVER_ERROR", "TOOL_UNAVAILABLE"):
                    inner = dict(clingo_receipt.get("result") or {})
                    inner["languages"] = languages
                    inner["attack_paths_count"] = len(paths_doc)
                    inner["mitigation_languages"] = mit_langs
                    error = (str(err_dict["code"]), str(err_dict["message"])) if isinstance(err_dict, Mapping) else None
                    return Outcome(
                        clingo_receipt["status"],
                        bounds=clingo_receipt["bounds"],
                        claims=clingo_receipt["claims"],
                        counterexample=clingo_receipt["counterexample"],
                        error=error,
                        statistics=clingo_receipt.get("statistics") or {},
                        result=inner,
                    )
            except (ImportError, LogosError):
                pass

        return _solve_cutset_fallback(
            problem_name,
            paths_doc,
            exact_limit=limit,
            languages=languages,
            mitigation_languages=mit_langs,
        )

    backend_name = "clingo+exact-fallback" if use_clingo else "exact-fallback"
    return issue(
        Subject(problem_name, "optimization", dict(attack_graph)),
        Backend(backend_name, __version__, None, "in-process"),
        _run,
    )


solve_mitigation_cutset = mitigation_cutset
