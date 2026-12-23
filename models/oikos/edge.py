"""Oikos: the edge policy (OPA) cannot be bypassed.

The policy is read from its real files and compared with the statements below, which are written down here a second
time and on purpose: whoever opens a path has to change both. Harvested from Oikos (proofs/prove.py).

Assumed, not proven: OPA's io.jwt.decode_verify, Envoy and Envoy Gateway do what they document. Request paths have at
most eight segments, which is why this is a bounded result.
"""

import yaml
import z3

from logos.lower import Unsupported, rego
from logos.runners.smt import Problem, Sources

UPSTREAM = "Oikos"

# SecurityConfig.PUBLIC_ROUTES in Modulo, without its actuator and API documentation.
PUBLIC = [("api", "health"), ("api", "simple-health"), ("api", "s"), ("api", "plugin-state", "callback"), ("api", "public"), ("api", "taxii2"), ("ws",)]
# Controllers with @PreAuthorize("hasRole('ADMIN')") there, and paths reserved for administration.
ADMIN = [("api", "plugins"), ("api", "marketplace", "trust", "publishers"), ("api", "security"), ("api", "admin"), ("api", "actuator")]
SHARED = [("api", "plugins", "submissions"), ("api", "plugins", "calendar-task-manager")]
READING = ("GET", "HEAD")
GATE = "client-modulo-load-test"  # the release gate signs in as itself and counts as an editor


def edge_statements(r, allow):
    def under(prefixes):
        return z3.Or(*[r.starts_with(*p) for p in prefixes])

    def granted(role):
        holds = z3.Or(r.role(role), r.role(GATE)) if role == "editor" else r.role(role)
        return z3.And(r.genuine, r.expires, holds)

    preflight = z3.And(r.method == "OPTIONS", r.header("origin")[0], r.header("access-control-request-method")[0])
    needs_token = z3.Not(z3.Or(under(PUBLIC), preflight))
    odd = z3.Union(*[z3.Re(c) for c in (";", "\\", "\n", "\r", "\0")])
    anything = z3.Star(z3.AllChar(z3.ReSort(z3.StringSort())))
    ambiguous = z3.Or(*[z3.And(i < r.length, z3.Or(s == ".", s == "..", z3.And(s == "", i < r.length - 1), z3.InRe(s, z3.Concat(anything, odd, anything))))
                        for i, s in enumerate(r.path)])
    admin_only = z3.And(under(ADMIN), z3.Not(under(SHARED)))
    writing = z3.And(*[r.method != m for m in READING])
    plugin_role = z3.And(z3.Or(granted("plugin-developer"), granted("plugin-reviewer")), r.starts_with("api", "plugins", "submissions"))
    roles = [granted(name) for name in ("admin", "editor", "viewer", "plugin-developer", "plugin-reviewer")]
    # (name, condition under which it would be violated)
    never = [
        ("no request passes without a genuine token, except to public routes", z3.And(allow, needs_token, z3.Not(z3.And(r.genuine, r.expires)))),
        ("a genuine token passes only with a role in Modulo", z3.And(allow, needs_token, z3.Not(z3.Or(*roles)))),
        ("administration needs the admin role", z3.And(allow, needs_token, admin_only, z3.Not(granted("admin")))),
        ("public routes and administration do not overlap", z3.And(under(PUBLIC), admin_only)),
        ("viewers cannot write", z3.And(allow, needs_token, writing, z3.Not(z3.Or(granted("admin"), granted("editor"), plugin_role)))),
        ("no path passes that Tomcat could read differently", z3.And(allow, ambiguous)),
    ]

    def only_role(name):
        return z3.And(r.genuine, r.expires, r.role(name), *[z3.Not(says) for other, says in r.says.items() if other != name])

    # A policy that refuses everything would satisfy all of the above.
    possible = [
        ("an admin can administer", z3.And(allow, needs_token, admin_only, only_role("admin"))),
        ("the release gate can write", z3.And(allow, needs_token, r.method == "POST", only_role(GATE))),
        ("an editor can write", z3.And(allow, needs_token, r.method == "POST", only_role("editor"))),
        ("a viewer can read", z3.And(allow, needs_token, only_role("viewer"))),
        ("a share link works without a token", z3.And(allow, r.starts_with("api", "s"), r.method == "GET", z3.Not(r.genuine))),
    ]
    return never, possible


def ways_in(sources):
    """The parts that are plain facts about the manifests: the policy is asked, for every way in."""
    objects = sources.objects("apps/modulo/modulo.yaml")
    named = {(o["kind"], o["metadata"]["name"]): o for o in objects}
    backend = {name for (kind, name), o in named.items() if kind == "Service" and (o["spec"].get("selector") or {}).get("app") == "modulo-backend"}
    guarded = {t["name"] for (kind, _), o in named.items() if kind == "SecurityPolicy"
               and o["spec"].get("extAuth", {}).get("failOpen") is False
               and [b["name"] for b in o["spec"]["extAuth"]["grpc"]["backendRefs"]] == ["opa-ext-authz"]
               for t in o["spec"]["targetRefs"] if t["kind"] == "HTTPRoute" and "sectionName" not in t}
    problems = []
    for (kind, name), o in named.items():
        if kind == "HTTPRoute" and backend & {b["name"] for rule in o["spec"]["rules"] for b in rule.get("backendRefs", [])} and name not in guarded:
            problems.append(f"route {name} reaches the backend without asking OPA")
        if kind in ("GRPCRoute", "TCPRoute", "TLSRoute", "Ingress") or (kind == "Service" and o["spec"].get("type", "ClusterIP") != "ClusterIP"):
            problems.append(f"{kind} {name} is a way in that this proof does not cover")
    if "backend" in backend:
        problems.append("the frontend's nginx can forward requests to the backend behind OPA's back")
    env = {e["name"]: e.get("value") for e in named["Rollout", "modulo-backend"]["spec"]["template"]["spec"]["containers"][0]["env"]}
    return problems, {"issuer": env["MODULO_SECURITY_OIDC_ISSUER_URI"], "jwks_url": env["MODULO_SECURITY_OIDC_JWK_SET_URI"], "audience": "modulo-api"}


def problem(root):
    sources = Sources(root)
    problems, trust = ways_in(sources)
    policy = root / "policies/opa/modulo-edge"
    shipped = {name for g in yaml.safe_load(sources.read("policies/opa/modulo-edge/kustomization.yaml"))["configMapGenerator"] for name in g["files"]}
    texts = {name: sources.read(f"policies/opa/modulo-edge/{name}") for name in sorted(shipped)}
    unknown = {p.name for p in policy.glob("*.rego") if not p.name.endswith("_test.rego")} - shipped
    decision = yaml.safe_load(texts["config.yaml"])["plugins"]["envoy_ext_authz_grpc"]["path"]
    facts = [
        ("every way to Modulo's backend asks OPA", not problems, "; ".join(problems)),
        ("OPA gets every file of the policy", not unknown, ", ".join(sorted(unknown))),
        ("Envoy gets the decision that is proven here", decision == "envoy/authz/decision", decision),
    ]
    request = rego.Request()
    try:
        allow = rego.Interpreter(rego.residual(policy, "data.envoy.authz.decision.allowed = true"), request, trust).allowed()
    except Unsupported as reason:
        return Problem(files=sources.files, facts=[*facts, ("the edge policy can be modelled", False, str(reason))])
    never, possible = edge_statements(request, allow)
    return Problem([request.wellformed], never, possible, facts, sources.files, {"path_segments": rego.SEGMENTS})
