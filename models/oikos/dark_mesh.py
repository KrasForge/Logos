"""Oikos: the dark mesh stays dark.

MCP and debugger ports (8100 to 8350, and Laplace's 1236) are reached only from the namespaces listed here, only with
mutual TLS, and never from outside the cluster. The network policies are read from their real files. The lists are
written down here a second time and on purpose: whoever opens a connection has to change both.
Harvested from Oikos (proofs/prove.py) and extended.

Assumed, not proven: Cilium enforces its policies as documented, and a server that is given a client CA asks for a
certificate (the cluster tests of Oikos check that one with real connections).
"""

import re

import yaml
import z3

from logos.lower import Unsupported, cilium
from logos.runners.smt import Problem, Sources

UPSTREAM = "Oikos"

# Who may open a connection to a dark port of an application, besides the application itself.
DARK_PEERS = {
    "metron": {"techne"},
    "laplace": {"techne", "praxis", "tailscale"},
    "logos": {"praxis", "techne", "modulo"},
    "morphe": {"praxis", "techne"},
    "chora": {"praxis", "techne"},
    "audit-core": {"techne", "modulo"},
}


def dark(port):
    return z3.Or(z3.And(port >= 8100, port <= 8350), port == 1236)


# Who may open a connection to a pod of the application, on any port (plan, section 3.2).
MAY_CONNECT = {
    "modulo": {"modulo", "envoy-gateway-system", "observability", "cnpg-system", "release-gates"},
    "praxis": {"praxis", "techne", "modulo", "tailscale", "keda", "observability"},  # the last two read /metrics
    "noesis": {"noesis", "praxis", "techne", "modulo", "tailscale", "observability"},
    "metron": {"metron", "techne"},
    "techne": {"praxis"},
    "laplace": {"techne", "praxis", "tailscale"},
    "logos": {"praxis", "techne", "modulo"},
    "morphe": {"praxis", "techne"},
    "chora": {"praxis", "techne"},
    "audit-core": {"techne", "modulo"},  # it runs hostile repositories
    "garden": {"envoy-gateway-system"},  # the public site
}
# Who may reach Modulo's web port: only through the gateway, where OPA decides; the release gate
# calls the canary directly and Modulo checks its token like any other.
MODULO_WEB = {"modulo", "envoy-gateway-system", "release-gates"}
# Who may use Noesis without TLS (port 8000): metrics and the tailnet proxy (Modulo uses mTLS :8443, OIKOS-204).
NOESIS_PLAIN = {"noesis", "observability", "tailscale"}
# Applications that may open connections to the internet, and to which ports.
INTERNET = {"modulo": {80, 443}, "noesis": {80, 443}, "metron": {80, 443}}
TECHNE_INTERNET = "generativelanguage.googleapis.com"


def applications(root, sources):
    """The namespaces of tier `apps`, with their manifests."""
    found = {}
    for path in sorted((root / "apps").glob("*/*.yaml")):
        objects = sources.objects(str(path.relative_to(root)))
        for o in objects:
            if o["kind"] == "Namespace" and o["metadata"].get("labels", {}).get("oikos.io/tier") == "apps":
                found.setdefault(o["metadata"]["name"], []).extend(objects)
    return found


def mutual_tls_ports(objects):
    """Ports of containers that are given a CA for client certificates and nothing that would open another door."""
    ports = set()
    for o in objects:
        template = o.get("spec", {}).get("template") or {}
        for container in template.get("spec", {}).get("containers", []) if isinstance(template, dict) else []:
            words = [str(w) for w in [*container.get("command", []), *container.get("args", [])]]
            env = {e["name"]: str(e.get("value", "")) for e in container.get("env", [])}
            asks = any(re.match(r"--(tls-)?client-ca\b", w) for w in words) or any(re.search(r"CLIENT_CA(_FILE)?$", k) and v for k, v in env.items())
            health = {int(v) for k, v in env.items() if k.endswith("HEALTH_PORT") and v.isdigit()}
            health |= {int(m[1]) for w in words if (m := re.fullmatch(r"--health-port=(\d+)", w))}
            if asks:
                ports |= {p["containerPort"] for p in container.get("ports", [])} - health
    return ports


def statements(f, open_, apps):
    source, destination = f.source, f.destination
    world = z3.And(z3.Not(source.is_pod), source.entity == "world")
    to_world = z3.And(z3.Not(destination.is_pod), destination.entity == "world")

    def pod(endpoint, namespaces):
        return z3.And(endpoint.is_pod, z3.Or(*[endpoint.namespace == n for n in sorted(namespaces)]))

    never = []
    never.append(("a dark port is never reached from outside the cluster", z3.And(open_, dark(f.port), z3.Not(source.is_pod), pod(destination, apps))))
    never.append(("no application opens a dark port outside the cluster", z3.And(open_, dark(f.port), pod(source, apps), to_world)))
    for app, objects in sorted(apps.items()):
        peers = DARK_PEERS.get(app, set())
        foreign = z3.And(open_, dark(f.port), pod(destination, {app}), z3.Not(pod(source, {app})))
        never.append((f"the dark ports of {app} are reached only by {', '.join(sorted(peers)) or 'itself'}", z3.And(foreign, z3.Not(pod(source, peers)))))
        never.append((f"the dark ports of {app} are reached only with mutual TLS", z3.And(foreign, *[f.port != p for p in sorted(mutual_tls_ports(objects))])))
    never += [
        ("nothing outside the cluster connects to an application", z3.And(open_, world, pod(destination, apps))),
        ("Modulo's API is reached only through the gateway", z3.And(open_, pod(destination, {"modulo"}), f.port == 8080, z3.Not(pod(source, MODULO_WEB)))),
        ("Noesis without TLS is reached only as listed", z3.And(open_, pod(destination, {"noesis"}), f.port == 8000, z3.Not(pod(source, NOESIS_PLAIN)))),
        ("monitoring reaches only Noesis' plain port", z3.And(open_, pod(destination, {"noesis"}), pod(source, {"observability"}), f.port != 8000)),
        ("Techne reaches nothing of Metron but MCP", z3.And(open_, pod(destination, {"metron"}), pod(source, {"techne"}), f.port != 8150)),
    ]
    for app, peers in MAY_CONNECT.items():
        if app not in apps:
            continue
        never.append((f"only {', '.join(sorted(peers))} connect to {app}", z3.And(open_, pod(destination, {app}), z3.Not(pod(source, peers)))))
        allowed = z3.Or(*[f.port == p for p in sorted(INTERNET.get(app, ()))], z3.And(app == "techne", f.port == 443, destination.dns_name == TECHNE_INTERNET))
        never.append((f"{app} reaches the internet only as listed", z3.And(open_, pod(source, {app}), to_world, z3.Not(allowed))))
    possible = [
        ("the gateway reaches Modulo", z3.And(open_, pod(source, {"envoy-gateway-system"}), pod(destination, {"modulo"}), f.port == 8080)),
        ("Techne reaches Praxis", z3.And(open_, pod(source, {"techne"}), pod(destination, {"praxis"}))),
        ("Techne reaches Metron over MCP", z3.And(open_, pod(source, {"techne"}), pod(destination, {"metron"}), f.port == 8150)),
        ("Modulo reaches Noesis over mTLS", z3.And(open_, pod(source, {"modulo"}), pod(destination, {"noesis"}), f.port == 8443)),
        ("Techne reaches its model provider", z3.And(open_, pod(source, {"techne"}), to_world)),
    ]
    for app, port, callers in (("logos", 8300, ("praxis", "techne", "modulo")), ("morphe", 8250, ("praxis", "techne")), ("chora", 8200, ("praxis", "techne")),
                               ("audit-core", 8350, ("techne", "modulo")), ("garden", 8080, ("envoy-gateway-system",))):
        if app not in apps:
            continue
        name = app.capitalize()
        never.append((f"{name} opens no connection, not even inside the cluster", z3.And(open_, pod(source, {app}))))
        never.append((f"{name} answers on nothing but its one port", z3.And(open_, pod(destination, {app}), f.port != port)))
        possible += [(f"{who} reaches {name}", z3.And(open_, pod(source, {who}), pod(destination, {app}), f.port == port)) for who in callers]
    return never, possible


def closes_only(policy):
    """True for a policy that closes both ways and has no rule that admits something."""
    spec = policy.get("spec", {})
    return (
        "specs" not in policy
        and set(spec) == {"endpointSelector", "enableDefaultDeny", "ingress", "egress"}
        and spec["enableDefaultDeny"] == {"ingress": True, "egress": True}
        and not any(spec["ingress"] + spec["egress"])
    )


def stray_policies(root, applications):
    """Policies outside policies/cilium that could open a connection of an application. A policy
    only adds rights to pods of its own namespace, so those of other namespaces cannot."""
    stray = []
    for path in sorted(p for area in ("apps", "clusters/prod", "infrastructure") for p in (root / area).rglob("*.yaml")):
        text = path.read_text()
        if "NetworkPolicy" not in text or "templates" in path.parts:  # the plugin chart, see README.md
            continue
        for o in yaml.safe_load_all(text):
            kind = o.get("kind", "") if isinstance(o, dict) else ""
            if not kind.endswith("NetworkPolicy"):
                continue
            namespace = o["metadata"].get("namespace")
            if kind == "CiliumClusterwideNetworkPolicy" and closes_only(o):
                continue
            if namespace is None or namespace in applications:  # without one it applies to the whole cluster
                stray.append(f"{kind} {o['metadata']['name']} in {path.relative_to(root)}")
    return stray


def problem(root):
    sources, flow = Sources(root), cilium.Flow()
    apps = applications(root, sources)
    policies = []
    for path in sorted((root / "policies/cilium").rglob("*.yaml")):
        policies += [o for o in sources.objects(str(path.relative_to(root))) if o["kind"].startswith("Cilium")]
    stray = stray_policies(root, apps)
    unlisted = sorted(set(apps) - set(MAY_CONNECT))
    facts = [
        ("every network policy for an application lives in policies/cilium", not stray, ", ".join(stray)),
        ("every application is listed here", not unlisted, ", ".join(unlisted)),
    ]
    try:
        never, possible = statements(flow, cilium.reachable(policies, flow), apps)
    except Unsupported as reason:
        return Problem(files=sources.files, facts=[*facts, ("the network policies can be modelled", False, str(reason))])
    return Problem([flow.wellformed], never, possible, facts, sources.files, witness=lambda model: cilium.packet(flow, model))
