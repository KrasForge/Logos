"""Z3 & Datalog infrastructure policy reachability diff analyzer (ADR-0019, OIKOS-104).

Compares ``current_policy`` and ``proposed_policy`` for ``/infra-plan`` and ``/custody-verify``,
proving via stratified Datalog transitive closure and Z3 SMT constraints:
1. ``net_none`` (and air-gapped custody) sandboxes cannot reach LAN or WAN sockets (directly, via
   shared network namespaces, or via proxy routes).
2. ``engagement_airgap``, ``pdk_nda_airgap``, and ``personal_vault`` mounts never cross-bind
   within a sandbox, across incompatible custody tiers, or into cloud/WAN-enabled sandboxes.
3. ``cgroup`` slice ``memory_max_mib`` sum (plus kernel headroom) never exceeds ``physical_ram_mib``.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any

import z3

from ..contracts import LogosError
from ..counterexample import trace
from ..receipt import BOUNDED, REFUTED, Backend, Outcome, Subject, claim, issue, worst
from ..runners.datalog import Program, solve

ISOLATED_CUSTODY_TIERS: frozenset[str] = frozenset({
    "engagement_airgap",
    "pdk_nda_airgap",
    "personal_vault",
})
AIRGAPPED_TIERS: frozenset[str] = frozenset({
    "engagement_airgap",
    "pdk_nda_airgap",
})
EXTERNAL_ZONES: frozenset[str] = frozenset({"lan", "wan"})

_REACHABILITY_DATALOG = """
netns_link(A, B) :- share_netns(A, B).
netns_link(B, A) :- share_netns(A, B).
netns_equiv(A, A) :- sandbox(A, _, _).
netns_equiv(A, B) :- netns_link(A, B).
netns_equiv(A, C) :- netns_equiv(A, B), netns_link(B, C).

can_reach_zone(S, Zone, Port) :- direct_socket(S, Zone, Port).
can_reach_zone(S, Zone, Port) :- netns_equiv(S, Peer), direct_socket(Peer, Zone, Port).
can_reach_zone(S, Zone, Port) :- proxy_to_zone(S, Zone, Port).
can_reach_zone(S, Zone, Port) :- proxy_to_sandbox(S, Target), can_reach_zone(Target, Zone, Port).

net_none_socket_violation(S, Zone, Port) :-
    is_net_none(S),
    can_reach_zone(S, Zone, Port),
    external_zone(Zone).

cross_bind_same_sandbox(S, TierA, TierB) :-
    sandbox_mount(S, _, TierA, _),
    sandbox_mount(S, _, TierB, _),
    isolated_tier(TierA),
    ne(TierA, TierB).

cross_bind_tier_mismatch(S, Path, SandboxTier, MountTier) :-
    sandbox(S, SandboxTier, _),
    sandbox_mount(S, Path, MountTier, _),
    isolated_tier(MountTier),
    ne(SandboxTier, MountTier).

cross_bind_shared_path(SA, SB, Path, TierA, TierB) :-
    sandbox(SA, TierA, _),
    sandbox(SB, TierB, _),
    sandbox_mount(SA, Path, _, _),
    sandbox_mount(SB, Path, _, _),
    isolated_tier(TierA),
    ne(SA, SB),
    ne(TierA, TierB).

custody_egress_violation(S, Tier, "wan_reachability") :-
    sandbox(S, Tier, _),
    isolated_tier(Tier),
    can_reach_zone(S, "wan", _).

custody_egress_violation(S, Tier, "cloud_llm_egress") :-
    sandbox(S, Tier, "cloud_api"),
    isolated_tier(Tier).
"""


@dataclass(frozen=True)
class _ParsedPolicy:
    physical_ram_mib: int | None
    min_headroom_mib: int
    swap_enabled: bool
    cgroup_slices: dict[str, tuple[int, int]]  # name -> (memory_low_mib, memory_max_mib)
    sandboxes: dict[str, dict[str, Any]]
    direct_sockets: list[tuple[str, str, int]]  # (sandbox, zone, port)
    mounts: list[tuple[str, str, str, str]]  # (sandbox, host_path, tier, mode)
    share_netns: list[tuple[str, str]]
    proxy_to_zone: list[tuple[str, str, int]]
    proxy_to_sandbox: list[tuple[str, str]]


def _parse_int(val: Any, label: str, *, allow_zero: bool = True) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise LogosError("INVALID_DOCUMENT", f"{label} must be an integer")
    if (allow_zero and val < 0) or (not allow_zero and val <= 0):
        raise LogosError("INVALID_DOCUMENT", f"{label} out of range: {val}")
    return val


def _normalize_zone(raw: str) -> str:
    z = raw.strip().lower()
    if z in ("lan", "local_lan", "private_net"):
        return "lan"
    if z in ("wan", "internet", "external", "public", "egress"):
        return "wan"
    if z in ("loopback", "localhost", "local_loopback_only", "lo"):
        return "loopback"
    if z in ("none", "net_none"):
        return "none"
    return z


def _parse_socket_entry(sandbox_id: str, entry: Any, idx: int) -> tuple[str, str, int]:
    if isinstance(entry, str):
        parts = entry.split(":")
        zone = _normalize_zone(parts[0])
        port = int(parts[1]) if len(parts) > 1 and parts[1].isdigit() else 0
        return (sandbox_id, zone, port)
    if isinstance(entry, Mapping):
        zone = _normalize_zone(str(entry.get("zone") or entry.get("target") or "wan"))
        port_raw = entry.get("port", 0)
        port = _parse_int(port_raw, f"sandbox {sandbox_id!r}.sockets[{idx}].port") if port_raw is not None else 0
        return (sandbox_id, zone, port)
    raise LogosError("INVALID_DOCUMENT", f"sandbox {sandbox_id!r}.sockets[{idx}] must be string or object")


def _parse_policy(policy: Mapping[str, Any], label: str) -> _ParsedPolicy:
    if not isinstance(policy, Mapping):
        raise LogosError("INVALID_DOCUMENT", f"{label} must be a JSON object")

    physical_ram_mib: int | None = None
    if "physical_ram_mib" in policy and policy["physical_ram_mib"] is not None:
        physical_ram_mib = _parse_int(policy["physical_ram_mib"], f"{label}.physical_ram_mib", allow_zero=False)
    min_headroom_mib = _parse_int(policy.get("min_headroom_mib", 0), f"{label}.min_headroom_mib", allow_zero=True)
    swap_enabled = bool(policy.get("swap_enabled", False))

    # Parse cgroup_slices
    cgroup_slices: dict[str, tuple[int, int]] = {}
    raw_slices = policy.get("cgroup_slices") or {}
    if not isinstance(raw_slices, Mapping):
        raise LogosError("INVALID_DOCUMENT", f"{label}.cgroup_slices must be an object")
    for sname, cfg in sorted(raw_slices.items()):
        if not isinstance(cfg, Mapping):
            raise LogosError("INVALID_DOCUMENT", f"{label}.cgroup_slices[{sname!r}] must be an object")
        mem_max = _parse_int(cfg.get("memory_max_mib"), f"{label}.cgroup_slices[{sname!r}].memory_max_mib", allow_zero=False)
        mem_low = _parse_int(cfg.get("memory_low_mib", 0), f"{label}.cgroup_slices[{sname!r}].memory_low_mib", allow_zero=True)
        cgroup_slices[str(sname)] = (mem_low, mem_max)

    # Parse sandboxes (list or dict)
    raw_sbs = policy.get("sandboxes") or []
    sb_list: list[Mapping[str, Any]] = []
    if isinstance(raw_sbs, list):
        sb_list = raw_sbs
    elif isinstance(raw_sbs, Mapping):
        sb_list = [{"id": k, **v} if isinstance(v, Mapping) else {"id": k} for k, v in sorted(raw_sbs.items())]
    else:
        raise LogosError("INVALID_DOCUMENT", f"{label}.sandboxes must be a list or object")

    sandboxes: dict[str, dict[str, Any]] = {}
    direct_sockets: list[tuple[str, str, int]] = []
    mounts: list[tuple[str, str, str, str]] = []
    share_netns: list[tuple[str, str]] = []

    for idx, sb in enumerate(sb_list):
        if not isinstance(sb, Mapping):
            raise LogosError("INVALID_DOCUMENT", f"{label}.sandboxes[{idx}] must be an object")
        sid = sb.get("id")
        if not isinstance(sid, str) or not sid:
            raise LogosError("INVALID_DOCUMENT", f"{label}.sandboxes[{idx}].id must be a non-empty string")
        if sid in sandboxes:
            raise LogosError("INVALID_DOCUMENT", f"{label} duplicate sandbox id {sid!r}")

        tier = str(sb.get("custody_tier") or sb.get("tier") or "internal_eng")
        net_mode = _normalize_zone(str(sb.get("network") or ("none" if sb.get("net_none") else "none")))
        is_net_none = bool(sb.get("net_none", False)) or net_mode == "none" or tier in AIRGAPPED_TIERS
        llm_egress = str(sb.get("llm_egress") or "blocked").strip().lower()
        if llm_egress in ("cloud", "external_api", "zero_retention_api", "zero_retention_api_or_local"):
            llm_egress_norm = "cloud_api"
        elif llm_egress in ("local", "local_weights_only", "blocked", "none"):
            llm_egress_norm = llm_egress
        else:
            llm_egress_norm = llm_egress

        sandboxes[sid] = {
            "id": sid,
            "custody_tier": tier,
            "network": net_mode,
            "net_none": is_net_none,
            "llm_egress": llm_egress_norm,
        }

        if net_mode in EXTERNAL_ZONES:
            direct_sockets.append((sid, net_mode, 0))

        for s_idx, sock in enumerate(sb.get("sockets") or sb.get("egress_rules") or sb.get("nftables_allow") or []):
            direct_sockets.append(_parse_socket_entry(sid, sock, s_idx))

        if sb.get("share_netns_with"):
            peer = str(sb["share_netns_with"])
            share_netns.append((sid, peer))

        for m_idx, mnt in enumerate(sb.get("mounts") or []):
            if not isinstance(mnt, Mapping):
                raise LogosError("INVALID_DOCUMENT", f"{label}.sandboxes[{sid!r}].mounts[{m_idx}] must be an object")
            hpath = str(mnt.get("host_path") or mnt.get("source") or "").strip()
            if not hpath:
                raise LogosError("INVALID_DOCUMENT", f"{label}.sandboxes[{sid!r}].mounts[{m_idx}] missing host_path")
            mtier = str(mnt.get("custody_tier") or mnt.get("tier") or tier)
            mode = str(mnt.get("mode") or ("rw" if not mnt.get("read_only", False) else "ro")).lower()
            mounts.append((sid, hpath, mtier, mode))

    # Optional proxy routes / network bridges
    proxy_to_zone: list[tuple[str, str, int]] = []
    proxy_to_sandbox: list[tuple[str, str]] = []
    for idx, route in enumerate(policy.get("network_bridges") or policy.get("proxy_routes") or []):
        if not isinstance(route, Mapping):
            raise LogosError("INVALID_DOCUMENT", f"{label}.network_bridges[{idx}] must be an object")
        src = str(route.get("from_sandbox") or route.get("src") or "")
        if not src:
            raise LogosError("INVALID_DOCUMENT", f"{label}.network_bridges[{idx}] missing from_sandbox")
        if route.get("to_sandbox"):
            proxy_to_sandbox.append((src, str(route["to_sandbox"])))
        if route.get("to_zone"):
            z = _normalize_zone(str(route["to_zone"]))
            p = _parse_int(route.get("port", 0), f"{label}.network_bridges[{idx}].port")
            proxy_to_zone.append((src, z, p))

    return _ParsedPolicy(
        physical_ram_mib=physical_ram_mib,
        min_headroom_mib=min_headroom_mib,
        swap_enabled=swap_enabled,
        cgroup_slices=cgroup_slices,
        sandboxes=sandboxes,
        direct_sockets=sorted(set(direct_sockets)),
        mounts=sorted(set(mounts)),
        share_netns=sorted(set(share_netns)),
        proxy_to_zone=sorted(set(proxy_to_zone)),
        proxy_to_sandbox=sorted(set(proxy_to_sandbox)),
    )


def _analyze_single_policy(parsed: _ParsedPolicy, timeout_ms: int) -> dict[str, Any]:
    facts: dict[str, list[Any]] = {
        "sandbox": [[sid, sb["custody_tier"], sb["llm_egress"]] for sid, sb in sorted(parsed.sandboxes.items())],
        "is_net_none": [[sid] for sid, sb in sorted(parsed.sandboxes.items()) if sb["net_none"]],
        "external_zone": [["lan"], ["wan"]],
        "isolated_tier": [[t] for t in sorted(ISOLATED_CUSTODY_TIERS)],
        "direct_socket": [[s, z, p] for s, z, p in parsed.direct_sockets],
        "share_netns": [[a, b] for a, b in parsed.share_netns],
        "proxy_to_zone": [[s, z, p] for s, z, p in parsed.proxy_to_zone],
        "proxy_to_sandbox": [[a, b] for a, b in parsed.proxy_to_sandbox],
        "sandbox_mount": [[s, path, tier, mode] for s, path, tier, mode in parsed.mounts],
    }
    program = Program.read(_REACHABILITY_DATALOG, facts)
    model = solve(program)

    reachable_sockets = sorted(
        (str(r[0]), str(r[1]), int(r[2])) for r in model.rows("can_reach_zone")
    )
    net_none_violations = [
        {
            "sandbox": str(r[0]),
            "zone": str(r[1]),
            "port": int(r[2]),
            "because": model.leaves("net_none_socket_violation", r),
        }
        for r in model.rows("net_none_socket_violation")
    ]

    # Deduplicate symmetric cross-bind pairs cleanly
    cross_bind_violations: list[dict[str, Any]] = []
    seen_same: set[tuple[str, str, str]] = set()
    for r in model.rows("cross_bind_same_sandbox"):
        sb_id, t1, t2 = str(r[0]), str(r[1]), str(r[2])
        key = (sb_id, min(t1, t2), max(t1, t2))
        if key not in seen_same:
            seen_same.add(key)
            cross_bind_violations.append({
                "kind": "same_sandbox_cross_bind",
                "sandbox": sb_id,
                "tiers": [key[1], key[2]],
                "because": model.leaves("cross_bind_same_sandbox", r),
            })
    for r in model.rows("cross_bind_tier_mismatch"):
        cross_bind_violations.append({
            "kind": "mount_tier_mismatch",
            "sandbox": str(r[0]),
            "host_path": str(r[1]),
            "sandbox_tier": str(r[2]),
            "mount_tier": str(r[3]),
            "because": model.leaves("cross_bind_tier_mismatch", r),
        })
    seen_shared: set[tuple[str, str, str]] = set()
    for r in model.rows("cross_bind_shared_path"):
        sa, sb_id, path, ta, tb = str(r[0]), str(r[1]), str(r[2]), str(r[3]), str(r[4])
        skey = (min(sa, sb_id), max(sa, sb_id), path)
        if skey not in seen_shared:
            seen_shared.add(skey)
            cross_bind_violations.append({
                "kind": "shared_path_cross_bind",
                "sandboxes": [skey[0], skey[1]],
                "host_path": path,
                "tiers": sorted({ta, tb}),
                "because": model.leaves("cross_bind_shared_path", r),
            })

    custody_egress_violations = [
        {
            "sandbox": str(r[0]),
            "custody_tier": str(r[1]),
            "reason": str(r[2]),
            "because": model.leaves("custody_egress_violation", r),
        }
        for r in model.rows("custody_egress_violation")
    ]

    # Z3 formal verification of cgroup memory budget & symbolic isolation consistency
    cgroup_violations: list[dict[str, Any]] = []
    total_slice_max_mib = sum(mx for _, mx in parsed.cgroup_slices.values())
    z3_cgroup_proved = True

    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    slice_max_vars: list[Any] = []
    for sname, (low_mib, max_mib) in sorted(parsed.cgroup_slices.items()):
        v_low = z3.Int(f"low_{sname}")
        v_max = z3.Int(f"max_{sname}")
        solver.add(v_low == low_mib, v_max == max_mib)
        slice_max_vars.append(v_max)
        if low_mib > max_mib:
            cgroup_violations.append({
                "kind": "memory_low_exceeds_max",
                "slice": sname,
                "memory_low_mib": low_mib,
                "memory_max_mib": max_mib,
            })

    if parsed.physical_ram_mib is not None and slice_max_vars:
        # Prove via Z3 UNSAT that total_max + headroom > physical_ram_mib is impossible
        solver.push()
        solver.add(z3.Sum(slice_max_vars) + parsed.min_headroom_mib > parsed.physical_ram_mib)
        verdict = solver.check()
        solver.pop()
        if verdict == z3.sat:
            z3_cgroup_proved = False
            overshoot = (total_slice_max_mib + parsed.min_headroom_mib) - parsed.physical_ram_mib
            cgroup_violations.append({
                "kind": "cgroup_sum_exceeds_physical_ram",
                "slice_sum_mib": total_slice_max_mib,
                "min_headroom_mib": parsed.min_headroom_mib,
                "physical_ram_mib": parsed.physical_ram_mib,
                "overshoot_mib": overshoot,
                "swap_enabled": parsed.swap_enabled,
                "slices": {k: v[1] for k, v in sorted(parsed.cgroup_slices.items())},
            })
        elif verdict == z3.unknown:
            z3_cgroup_proved = False

    # Z3 cross-check on net_none and cross-bind boolean reachability assertions
    iso_solver = z3.Solver()
    iso_solver.set("timeout", timeout_ms)
    reach_bools: dict[tuple[str, str], Any] = {}
    for sid in sorted(parsed.sandboxes):
        for zone in ("lan", "wan"):
            b = z3.Bool(f"reach_{sid}_{zone}")
            is_r = any(s == sid and z == zone for s, z, _ in reachable_sockets)
            iso_solver.add(b == is_r)
            reach_bools[(sid, zone)] = b
    # Check whether any net_none sandbox can reach lan or wan
    bad_net_none = [
        z3.Or(reach_bools[(sid, "lan")], reach_bools[(sid, "wan")])
        for sid, sb in sorted(parsed.sandboxes.items())
        if sb["net_none"]
    ]
    z3_net_none_proved = True
    if bad_net_none:
        iso_solver.push()
        iso_solver.add(z3.Or(bad_net_none))
        if iso_solver.check() == z3.sat:
            z3_net_none_proved = False
        iso_solver.pop()

    return {
        "reachable_sockets": reachable_sockets,
        "mounts": parsed.mounts,
        "cgroup_slices": {k: {"memory_low_mib": v[0], "memory_max_mib": v[1]} for k, v in sorted(parsed.cgroup_slices.items())},
        "total_slice_max_mib": total_slice_max_mib,
        "physical_ram_mib": parsed.physical_ram_mib,
        "min_headroom_mib": parsed.min_headroom_mib,
        "net_none_violations": net_none_violations,
        "cross_bind_violations": cross_bind_violations,
        "custody_egress_violations": custody_egress_violations,
        "cgroup_violations": cgroup_violations,
        "z3_net_none_proved": z3_net_none_proved,
        "z3_cgroup_proved": z3_cgroup_proved and len(cgroup_violations) == 0,
    }


def policy_reachability_diff(
    current_policy: Mapping[str, Any],
    proposed_policy: Mapping[str, Any],
    *,
    name: str = "oikos_policy_reachability_diff",
    timeout_ms: int = 5000,
) -> dict[str, Any]:
    """Compute exact Z3/Datalog reachability & custody diff between ``current_policy`` and ``proposed_policy``.

    Proves whether:
    1. ``net_none`` (and air-gapped) sandboxes can reach LAN/WAN sockets.
    2. ``engagement_airgap`` / ``pdk_nda_airgap`` / ``personal_vault`` mounts cross-bind or leak.
    3. ``cgroup`` slice ``memory_max_mib`` sum (plus headroom) exceeds ``physical_ram_mib``.

    Returns a ``logos.receipt-v1`` with ``VERIFIED_BOUNDED`` when ``proposed_policy`` satisfies all
    safety invariants, or ``REFUTED`` with a minimal counterexample detailing every violation and
    exact capability delta from ``current_policy``.
    """
    if isinstance(timeout_ms, bool) or not isinstance(timeout_ms, int) or timeout_ms < 50 or timeout_ms > 60_000:
        raise LogosError("INVALID_DOCUMENT", "timeout_ms must be an integer in 50..60000")

    def _run() -> Outcome:
        cur_parsed = _parse_policy(current_policy, "current_policy")
        prop_parsed = _parse_policy(proposed_policy, "proposed_policy")
        if not prop_parsed.sandboxes and not prop_parsed.cgroup_slices:
            raise LogosError("VACUOUS_SPEC_ERROR", "proposed_policy defines neither sandboxes nor cgroup_slices")

        cur = _analyze_single_policy(cur_parsed, timeout_ms)
        prop = _analyze_single_policy(prop_parsed, timeout_ms)

        cur_sockets = set(cur["reachable_sockets"])
        prop_sockets = set(prop["reachable_sockets"])
        added_sockets = [
            {"sandbox": s, "zone": z, "port": p} for s, z, p in sorted(prop_sockets - cur_sockets)
        ]
        removed_sockets = [
            {"sandbox": s, "zone": z, "port": p} for s, z, p in sorted(cur_sockets - prop_sockets)
        ]

        cur_mounts = set(cur["mounts"])
        prop_mounts = set(prop["mounts"])
        added_mounts = [
            {"sandbox": s, "host_path": hp, "custody_tier": t, "mode": m}
            for s, hp, t, m in sorted(prop_mounts - cur_mounts)
        ]
        removed_mounts = [
            {"sandbox": s, "host_path": hp, "custody_tier": t, "mode": m}
            for s, hp, t, m in sorted(cur_mounts - prop_mounts)
        ]

        all_slice_names = sorted(set(cur["cgroup_slices"]) | set(prop["cgroup_slices"]))
        cgroup_deltas: dict[str, dict[str, int | None]] = {}
        for sname in all_slice_names:
            b = cur["cgroup_slices"].get(sname, {}).get("memory_max_mib")
            a = prop["cgroup_slices"].get(sname, {}).get("memory_max_mib")
            if b != a:
                cgroup_deltas[sname] = {
                    "before_max_mib": b,
                    "after_max_mib": a,
                    "delta_mib": (a or 0) - (b or 0),
                }

        net_ok = len(prop["net_none_violations"]) == 0 and prop["z3_net_none_proved"]
        mount_ok = len(prop["cross_bind_violations"]) == 0 and len(prop["custody_egress_violations"]) == 0
        cgroup_ok = len(prop["cgroup_violations"]) == 0 and prop["z3_cgroup_proved"]

        claims_list = [
            claim(
                "net_none_socket_isolation",
                BOUNDED if net_ok else REFUTED,
                "" if net_ok else f"{len(prop['net_none_violations'])} net_none sandbox(es) can reach LAN/WAN",
            ),
            claim(
                "custody_mount_non_interference",
                BOUNDED if mount_ok else REFUTED,
                "" if mount_ok else f"{len(prop['cross_bind_violations'])} cross-bind and {len(prop['custody_egress_violations'])} custody-egress violation(s)",
            ),
            claim(
                "cgroup_memory_within_physical_ram",
                BOUNDED if cgroup_ok else REFUTED,
                "" if cgroup_ok else f"cgroup slice sum {prop['total_slice_max_mib']} MiB exceeds physical RAM {prop['physical_ram_mib']} MiB",
            ),
        ]

        status = worst(claims_list)
        counterexample = None
        if status == REFUTED:
            counterexample = trace(
                name,
                "oikos_policy_invariants",
                "invariant",
                [(None, {
                    "net_none_violations": prop["net_none_violations"],
                    "cross_bind_violations": prop["cross_bind_violations"],
                    "custody_egress_violations": prop["custody_egress_violations"],
                    "cgroup_violations": prop["cgroup_violations"],
                })],
                source="z3+datalog",
                minimal=True,
            )

        return Outcome(
            status,
            bounds={
                "sandboxes": len(prop_parsed.sandboxes),
                "cgroup_slices": len(prop_parsed.cgroup_slices),
                "physical_ram_mib": prop_parsed.physical_ram_mib,
                "timeout_ms": timeout_ms,
            },
            claims=claims_list,
            counterexample=counterexample,
            statistics={
                "added_sockets": len(added_sockets),
                "removed_sockets": len(removed_sockets),
                "added_mounts": len(added_mounts),
                "removed_mounts": len(removed_mounts),
                "net_none_violations": len(prop["net_none_violations"]),
                "cross_bind_violations": len(prop["cross_bind_violations"]),
                "custody_egress_violations": len(prop["custody_egress_violations"]),
                "cgroup_violations": len(prop["cgroup_violations"]),
            },
            result={
                "safe_to_apply": status == BOUNDED,
                "delta": {
                    "added_sockets": added_sockets,
                    "removed_sockets": removed_sockets,
                    "added_mounts": added_mounts,
                    "removed_mounts": removed_mounts,
                    "cgroup_deltas": cgroup_deltas,
                },
                "proposed_summary": {
                    "total_slice_max_mib": prop["total_slice_max_mib"],
                    "physical_ram_mib": prop["physical_ram_mib"],
                    "min_headroom_mib": prop["min_headroom_mib"],
                    "z3_net_none_proved": prop["z3_net_none_proved"],
                    "z3_cgroup_proved": prop["z3_cgroup_proved"],
                },
                "net_none_violations": prop["net_none_violations"],
                "cross_bind_violations": prop["cross_bind_violations"],
                "custody_egress_violations": prop["custody_egress_violations"],
                "cgroup_violations": prop["cgroup_violations"],
            },
        )

    return issue(
        Subject(name, "policy", {"current": dict(current_policy), "proposed": dict(proposed_policy)}),
        Backend("z3+logos-datalog", z3.get_version_string(), None, "in-process"),
        _run,
    )
