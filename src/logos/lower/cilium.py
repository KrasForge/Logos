"""Turns CiliumNetworkPolicies into a Z3 formula: which endpoint may open a connection to which.

Harvested from Oikos (proofs/network.py), with address ranges added. Any field without a model is an error.
"""
# mypy: ignore-errors
import ipaddress

import z3

from . import Unsupported

ENTITIES = {"world", "kube-apiserver", "host", "remote-node", "all", "cluster"}
NAMESPACE = "k8s:io.kubernetes.pod.namespace"


class Endpoint:
    def __init__(self, name):
        self.name = name
        self.is_pod = z3.Bool(f"{name}.is_pod")
        self.namespace = z3.String(f"{name}.namespace")
        self.entity = z3.String(f"{name}.entity")  # of something that is not a pod
        self.dns_name = z3.String(f"{name}.dns_name")
        self.address = z3.BitVec(f"{name}.address", 32)
        # Nothing outside the cluster is a pod, and a pod is never an outside entity.
        self.wellformed = z3.And(z3.Or(self.is_pod, *[self.entity == e for e in sorted(ENTITIES - {"all", "cluster"})]),
                                 z3.UGE(self.address, z3.BitVecVal(int(ipaddress.ip_address("1.0.0.0")), 32)))

    def label(self, key):
        return z3.String(f"{self.name}.label[{key}]")


class Flow:
    def __init__(self):
        self.source, self.destination = Endpoint("source"), Endpoint("destination")
        self.port, self.protocol = z3.Int("port"), z3.String("protocol")
        self.wellformed = z3.And(self.source.wellformed, self.destination.wellformed, self.port > 0, self.port < 65536,
                                 z3.Or(self.protocol == "TCP", self.protocol == "UDP"))


def only(mapping, allowed, where):
    unknown = set(mapping) - set(allowed)
    if unknown:
        raise Unsupported(f"{where} uses {', '.join(sorted(unknown))}, which this proof has no model for")


def selects(selector, endpoint, namespace):
    only(selector, {"matchLabels"}, "selector")
    labels = selector.get("matchLabels") or {}
    # Without a namespace label, a selector in a namespaced policy means the policy's own namespace.
    conditions = [endpoint.is_pod, endpoint.namespace == labels.get(NAMESPACE, namespace)]
    conditions += [endpoint.label(key.removeprefix("k8s:")) == value for key, value in labels.items() if key != NAMESPACE]
    return z3.And(*conditions)


def entity(name, endpoint):
    if name not in ENTITIES:
        raise Unsupported(f"entity {name}")
    if name == "all":
        return z3.BoolVal(True)
    if name == "cluster":
        return z3.Or(endpoint.is_pod, endpoint.entity != "world")
    return z3.And(z3.Not(endpoint.is_pod), endpoint.entity == name)


def within(text, endpoint):
    network = ipaddress.ip_network(text, strict=False)
    if network.version != 4:
        raise Unsupported(f"the IPv6 range {text}")
    shift = 32 - network.prefixlen
    return z3.LShR(endpoint.address, shift) == int(network.network_address) >> shift if shift < 32 else z3.BoolVal(True)


def addresses(rule, prefix, endpoint):
    """Address ranges speak of what is outside the cluster; Cilium knows pods and nodes by identity."""
    ranges = [within(text, endpoint) for text in rule.get(f"{prefix}CIDR", [])]
    for entry in rule.get(f"{prefix}CIDRSet", []):
        only(entry, {"cidr", "except"}, "CIDRSet")
        ranges.append(z3.And(within(entry["cidr"], endpoint), *[z3.Not(within(text, endpoint)) for text in entry.get("except", [])]))
    return [z3.And(entity("world", endpoint), inside) for inside in ranges]


def ports(rule, flow):
    if "toPorts" not in rule:
        return z3.BoolVal(True)
    options = []
    for group in rule["toPorts"]:
        only(group, {"ports", "rules"}, "toPorts")  # "rules" (DNS) only narrows what the ports allow
        for entry in group["ports"]:
            only(entry, {"port", "protocol"}, "port")
            protocol = entry.get("protocol", "ANY")
            options.append(z3.And(flow.port == int(entry["port"]), z3.BoolVal(True) if protocol == "ANY" else flow.protocol == protocol))
    return z3.Or(*options)


def direction(policy, flow, incoming):
    """The flows this policy admits for the pods it selects."""
    peer, namespace = (flow.source if incoming else flow.destination), policy["metadata"]["namespace"]
    prefix, admitted = ("from" if incoming else "to"), []
    for rule in policy["spec"].get("ingress" if incoming else "egress") or []:
        kinds = {f"{prefix}{kind}" for kind in ("Endpoints", "Entities", "CIDR", "CIDRSet")} | (set() if incoming else {"toFQDNs"})
        only(rule, kinds | {"toPorts"}, "rule")
        peers = [selects(s, peer, namespace) for s in rule.get(f"{prefix}Endpoints", [])]
        peers += [entity(e, peer) for e in rule.get(f"{prefix}Entities", [])]
        peers += addresses(rule, prefix, peer)
        for name in rule.get("toFQDNs", []):
            only(name, {"matchName"}, "toFQDNs")
            peers.append(z3.And(entity("world", peer), peer.dns_name == name["matchName"]))
        restricted = kinds & set(rule)
        admitted.append(z3.And(z3.Or(*peers) if restricted else z3.BoolVal(True), ports(rule, flow)))
    return z3.Or(*admitted)


def reachable(policies, flow):
    """True when neither side's policies drop the flow. A namespace without a policy is open."""
    sides = []
    for incoming, me in ((False, flow.source), (True, flow.destination)):
        chosen = []
        for policy in policies:
            only(policy["spec"], {"endpointSelector", "enableDefaultDeny", "ingress", "egress"}, "policy")
            only(policy["spec"].get("enableDefaultDeny", {}), {"ingress", "egress"}, "enableDefaultDeny")
            key = "ingress" if incoming else "egress"
            denies = policy["spec"].get("enableDefaultDeny", {}).get(key, key in policy["spec"])
            chosen.append((selects(policy["spec"]["endpointSelector"], me, policy["metadata"]["namespace"]), denies, direction(policy, flow, incoming)))
        denied_by_default = z3.Or(*[applies for applies, denies, _ in chosen if denies])
        admitted = z3.Or(*[z3.And(applies, admits) for applies, _, admits in chosen])
        sides.append(z3.Or(z3.Not(denied_by_default), admitted))
    return z3.And(*sides)


def packet(flow, model):
    """The connection of a model, in words."""
    def value(term):
        return model.eval(term, model_completion=True)

    def side(endpoint):
        if z3.is_true(value(endpoint.is_pod)):
            return {"namespace": value(endpoint.namespace).as_string()}
        found = {"entity": value(endpoint.entity).as_string()}
        if found["entity"] == "world":
            found["address"] = str(ipaddress.ip_address(value(endpoint.address).as_long()))
        return found

    return {"source": side(flow.source), "destination": side(flow.destination), "port": value(flow.port).as_long(), "protocol": value(flow.protocol).as_string()}
