"""Turns a Rego policy for HTTP requests into a Z3 formula. Harvested from Oikos (proofs/rego.py).

`opa eval --partial` reduces it to the conditions it puts on the request, with every
helper rule and constant already resolved. This module interprets that small residual language.
A construct it does not know is an error, never a guess.
"""
# mypy: ignore-errors
import hashlib
import json
import re
import subprocess

import z3

from .. import toolchain
from . import Unsupported

SEGMENTS = 8  # longest request path modelled; the policy looks at the first four
HTTP = ("input", "attributes", "request", "http")


def residual(directory, query):
    command = [str(toolchain.find("opa")), "eval", "--partial", "--format=json", "--unknowns=input", f"--data={directory}", "--ignore=*_test.rego", "--ignore=*.yaml", query]
    result = subprocess.run(command, capture_output=True, text=True)
    if result.returncode:
        raise Unsupported(f"opa cannot evaluate the policy: {result.stderr or result.stdout}")
    return json.loads(result.stdout)["partial"]


class Request:
    """A request nobody has checked yet: all of this is the attacker's choice."""

    def __init__(self):
        self.length = z3.Int("path.length")
        self.path = [z3.String(f"path[{i}]") for i in range(SEGMENTS)]
        self.method = z3.String("method")
        self.headers = {}
        # Facts about the bearer token. genuine: signed by the provider's current key for this issuer
        # and audience, and not expired. says[r]: its payload lists the group r, or
        # names the client if r is "client-NAME", true or not.
        self.genuine = z3.Bool("token.genuine")
        self.expires = z3.Bool("token.has_exp")
        self.says = {}
        self.facts = {}
        self.wellformed = z3.And(self.length >= 1, self.length <= SEGMENTS)

    def header(self, name):
        return self.headers.setdefault(name, (z3.Bool(f"header.{name}.present"), z3.String(f"header.{name}")))

    def role(self, name):
        return self.says.setdefault(name, z3.Bool(f"token.says.{name}"))

    def fact(self, name):
        return self.facts.setdefault(name, z3.Bool(name))

    def starts_with(self, *prefix):
        return z3.And(self.length >= len(prefix), *[self.path[i] == s for i, s in enumerate(prefix)])


class Path:
    pass


class Slice:
    """array.slice(input.parsed_path, low, high)"""

    def __init__(self, low, high):
        self.low, self.high = low, high


class Claims:
    def __init__(self, verified, at=()):
        self.verified, self.at = verified, at


class Opaque:
    """A value the proof only tracks by where it came from."""

    def __init__(self, text, sources):
        self.text, self.sources = text, frozenset(sources)


def go_regex(pattern):
    """The subset of Go's syntax used here has the same meaning in Python's parser."""
    from re import _constants as c  # type: ignore[attr-defined]
    from re import _parser as p  # type: ignore[attr-defined]

    any_char = z3.AllChar(z3.ReSort(z3.StringSort()))
    anything = z3.Star(any_char)

    def join(parts):
        return z3.Concat(*parts) if len(parts) > 1 else parts[0] if parts else z3.Re("")

    def one_of(items):
        parts = [z3.Re(chr(a)) if op is c.LITERAL else z3.Range(chr(a[0]), chr(a[1])) if op is c.RANGE else None for op, a in items]
        if None in parts:
            raise Unsupported(f"character class in {pattern}")
        return z3.Union(*parts) if len(parts) > 1 else parts[0]

    def item(op, arg):
        if op is c.LITERAL:
            return z3.Re(chr(arg))
        if op is c.IN:
            return one_of(arg)
        if op is c.MAX_REPEAT:
            low, high, inner = arg
            inner = join([item(*i) for i in inner])
            return z3.Loop(inner, low, high) if high is not c.MAXREPEAT else z3.Concat(z3.Loop(inner, low, low), z3.Star(inner)) if low else z3.Star(inner)
        raise Unsupported(f"{op} in {pattern}")

    def branch(items):
        items = list(items)
        start = bool(items) and items[0] == (c.AT, c.AT_BEGINNING)
        end = bool(items) and items[-1] == (c.AT, c.AT_END)
        middle = [item(*i) for i in items[start:len(items) - end]]
        return join(([] if start else [anything]) + middle + ([] if end else [anything]))

    parsed = p.parse(pattern)
    branches = parsed[0][1][1] if len(parsed) == 1 and parsed[0][0] is c.BRANCH else [parsed]
    parts = [branch(b) for b in branches]
    return z3.Union(*parts) if len(parts) > 1 else parts[0]


class Interpreter:
    """Every evaluation returns the possible (condition, value, variables) outcomes."""

    def __init__(self, partial, request, trust):
        self.request, self.trust = request, trust
        self.rules = {}
        for module in partial.get("modules", []):
            package = tuple(t["value"] for t in module["package"]["path"])
            for rule in module["rules"]:
                if "else" in rule:
                    raise Unsupported("else in a residual rule")
                if rule.get("default") and rule["head"]["value"]["value"] is False:
                    continue  # says only what a missing rule says here; any other default counts as a rule
                self.rules.setdefault((*package, rule["head"]["name"]), []).append(rule)
        self.queries = partial.get("queries") or []

    def allowed(self):
        return z3.simplify(z3.Or(*[self.holds(body, {}) for body in self.queries]))

    def holds(self, body, variables):
        return z3.Or(*[condition for condition, _ in self.run(body, variables)])

    def run(self, body, variables):
        states = [(z3.BoolVal(True), dict(variables))]
        for expression in body:
            if expression.get("with"):
                raise Unsupported("with")
            if expression.get("negated"):
                states = [(z3.And(c, z3.Not(self.holds([{**expression, "negated": False}], v))), v) for c, v in states]
            else:
                states = [(z3.And(c, c2), v2) for c, v in states for c2, v2 in self.expression(expression["terms"], v)]
        return states

    def expression(self, terms, variables):
        if isinstance(terms, dict):  # a bare term holds unless it is false or undefined
            return [(z3.And(c, value) if z3.is_bool(value) else c if value is not False else z3.BoolVal(False), v)
                    for c, value, v in self.term(terms, variables)]
        name = ".".join(t["value"] for t in terms[0]["value"])
        arguments = terms[1:]
        if name == "eq":
            return self.unify(arguments[0], arguments[1], variables)
        predicate = name in ("gt", "lt", "gte", "lte", "neq", "regex.match", "startswith", "endswith", "internal.member_2", "is_number")
        if predicate and len(arguments) == (1 if name == "is_number" else 2):
            return [(z3.And(c, value), v) for c, value, v in self.call(name, arguments, variables)]
        return [(z3.And(c, c2), v2) for c, value, v in self.call(name, arguments[:-1], variables)  # last argument is the result
                for c2, v2 in self.bind(arguments[-1], value, v)]

    def unify(self, left, right, variables):
        if left["type"] == "var" and left["value"] not in variables or left["type"] == "array":
            left, right = right, left
        return [(z3.And(c, c2), v2) for c, value, v in self.term(left, variables) for c2, v2 in self.bind(right, value, v)]

    def bind(self, pattern, value, variables):
        if pattern["type"] == "var" and pattern["value"] not in variables:
            return [(z3.BoolVal(True), {**variables, pattern["value"]: value})]
        if pattern["type"] == "array" and isinstance(value, tuple):
            states = [(z3.BoolVal(True), variables)] if len(value) == len(pattern["value"]) else []
            for part, item in zip(pattern["value"], value, strict=True):
                states = [(z3.And(c, c2), v2) for c, v in states for c2, v2 in self.bind(part, item, v)]
            return states
        if pattern["type"] == "array" and isinstance(value, Opaque):
            return self.bind(pattern, tuple(Opaque(f"{value.text}[{i}]", value.sources) for i in range(len(pattern["value"]))), variables)
        return [(z3.And(c, self.equal(value, other)), v) for c, other, v in self.term(pattern, variables)]

    def equal(self, a, b):
        if isinstance(b, (Path, Slice, Claims, Opaque)) and not isinstance(a, (Path, Slice, Claims, Opaque)):
            a, b = b, a
        if isinstance(a, Claims) and isinstance(b, str) and a.at == ("groups", "*"):
            return z3.And(a.verified, self.request.role(b))
        if isinstance(a, Claims) and isinstance(b, str) and a.at == ("client_id",):
            return z3.And(a.verified, self.request.role(f"client-{b}"))
        if isinstance(a, Slice) and isinstance(b, tuple):
            size = z3.If(self.request.length < a.high, self.request.length, z3.IntVal(a.high)) - a.low
            return z3.And(size == len(b), *[self.request.path[a.low + i] == s for i, s in enumerate(b)])
        if isinstance(a, Opaque) and not isinstance(b, (Path, Slice, Claims, Opaque, tuple, dict)) and not z3.is_expr(b):
            return self.request.fact(f"{a.text} == {b!r}")
        if isinstance(a, (Path, Slice, Claims, Opaque, tuple, dict)) or isinstance(b, (Path, Slice, Claims, Opaque, tuple, dict)):
            raise Unsupported(f"comparison of {a!r} and {b!r}")
        if not z3.is_expr(a) and not z3.is_expr(b):
            return z3.BoolVal(type(a) is type(b) and a == b)
        return a == b

    def term(self, term, variables):
        kind, value = term["type"], term["value"]
        if kind in ("string", "number", "boolean"):
            return [(z3.BoolVal(True), value, variables)]
        if kind == "var":
            if value not in variables:
                raise Unsupported(f"unbound variable {value}")
            return [(z3.BoolVal(True), variables[value], variables)]
        if kind in ("array", "set"):
            states = [(z3.BoolVal(True), (), variables)]
            for part in value:
                states = [(z3.And(c, c2), (*done, item), v2) for c, done, v in states for c2, item, v2 in self.term(part, v)]
            return states
        if kind == "object":
            states = [(z3.BoolVal(True), {}, variables)]
            for key, part in value:
                states = [(z3.And(c, c2), {**done, key["value"]: item}, v2) for c, done, v in states for c2, item, v2 in self.term(part, v)]
            return states
        if kind == "call":
            return self.call(".".join(t["value"] for t in value[0]["value"]), value[1:], variables)
        if kind == "ref":
            return self.reference(value, variables)
        if kind == "arraycomprehension":
            sources, free = set(), json.dumps(term, sort_keys=True)
            for name in set(re.findall(r'"type": "var", "value": "([^"]+)"', free)):
                if name in variables:
                    known = variables[name]
                    if not isinstance(known, Opaque):
                        raise Unsupported("comprehension over a request value")
                    sources |= known.sources
                    free = free.replace(name, known.text)
                elif name in ("input", "data"):
                    raise Unsupported("comprehension over a request value")
            return [(z3.BoolVal(True), Opaque(f"comprehension {hashlib.sha256(free.encode()).hexdigest()[:8]}", sources), variables)]
        raise Unsupported(kind)

    def reference(self, value, variables):
        head, rest = value[0]["value"], value[1:]
        if head in variables:
            return self.select(variables[head], rest, variables)
        names = tuple(t["value"] for t in value if t["type"] in ("string", "var"))
        if head == "input":
            if names[:2] == ("input", "parsed_path"):
                return self.select(Path(), value[2:], variables)
            if names == (*HTTP, "method"):
                return [(z3.BoolVal(True), self.request.method, variables)]
            if names[:5] == (*HTTP, "headers") and len(value) == 6 and value[5]["type"] == "string":
                present, text = self.request.header(names[5])
                return [(present, text, variables)]
            raise Unsupported(f"the policy reads {'.'.join(names)}, which this proof has no model for")
        if head == "data" and names in self.rules:
            rules = self.rules[names]
            if any("key" in rule["head"] for rule in rules):
                return [(z3.BoolVal(True), ("rule set", names), variables)]
            if any(rule["head"]["value"] != {"type": "boolean", "value": True} for rule in rules):
                raise Unsupported(f"rule {names} has a value")
            return [(z3.Or(*[self.holds(rule["body"], {}) for rule in rules]), True, variables)]
        raise Unsupported(f"reference to {names}")

    def select(self, base, rest, variables):
        if not rest:
            return [(z3.BoolVal(True), base, variables)]
        key = rest[0]
        bound = variables.get(key["value"]) if key["type"] == "var" else key["value"]
        if isinstance(base, Path):
            options = range(SEGMENTS) if bound is None else [bound]
            return [(self.request.length > i, self.request.path[i], variables if bound is not None else {**variables, key["value"]: i})
                    for i in options if i < SEGMENTS]
        if isinstance(base, Claims):
            step = "*" if key["type"] == "var" else bound
            return self.select(Claims(base.verified, (*base.at, step)), rest[1:], variables)
        if isinstance(base, Opaque):
            return self.select(Opaque(f"{base.text}.{'*' if bound is None else bound}", base.sources), rest[1:], variables)
        raise Unsupported(f"selection from {base!r}")

    def call(self, name, arguments, variables):
        states = [(z3.BoolVal(True), (), variables)]
        for argument in arguments:
            states = [(z3.And(c, c2), (*done, item), v2) for c, done, v in states for c2, item, v2 in self.term(argument, v)]
        return [(c, self.builtin(name, *values), v) for c, values, v in states]

    def builtin(self, name, *a):
        request = self.request
        if name in ("gt", "lt", "gte", "lte", "minus"):
            if isinstance(a[0], Opaque):
                return request.fact(f"{a[0].text} {name} {a[1]}")
            return {"gt": lambda: a[0] > a[1], "lt": lambda: a[0] < a[1], "gte": lambda: a[0] >= a[1],
                    "lte": lambda: a[0] <= a[1], "minus": lambda: a[0] - a[1]}[name]()
        if name == "neq":
            return z3.Not(self.equal(*a))
        if name == "count":
            if isinstance(a[0], Path):
                return request.length
            if isinstance(a[0], Opaque):
                return Opaque(f"count({a[0].text})", a[0].sources)
        if name == "array.slice" and isinstance(a[0], Path):
            return Slice(a[1], a[2])
        if name == "regex.match" and z3.is_string(a[1]):
            return z3.InRe(a[1], go_regex(a[0]))
        if name == "startswith" and z3.is_string(a[0]):
            return z3.PrefixOf(a[1], a[0])
        if name == "endswith" and z3.is_string(a[0]):
            return z3.SuffixOf(a[1], a[0])
        if name == "internal.member_2":
            item, collection = a
            if collection[:1] == ("rule set",):
                return z3.Or(*[z3.And(c, self.equal(value, item))
                               for rule in self.rules[collection[1]]
                               for c0, v0 in self.run(rule["body"], {})
                               for c, value, _ in [(z3.And(c0, c1), value, v) for c1, value, v in self.term(rule["head"]["key"], v0)]])
            return z3.Or(*[self.equal(item, other) for other in collection])
        if name == "regex.find_all_string_submatch_n" and z3.is_expr(a[1]):
            return Opaque(f"match({a[1]})", {str(a[1])})
        if name == "http.send":
            address = a[0].get("url")
            if not isinstance(address, str) or a[0].get("method") != "GET":
                raise Unsupported("http.send with an address or method that is not constant")
            return Opaque(f"GET {address}", {"keys of the provider" if address == self.trust["jwks_url"] else address})
        if name == "json.marshal":
            parts = a[0].values() if isinstance(a[0], dict) else a
            if all(isinstance(p, Opaque) for p in parts):
                return Opaque("json", frozenset().union(*[p.sources for p in parts]))
        if name == "io.jwt.decode_verify":
            constraints = a[1]
            certificate = constraints.get("cert")
            sound = (isinstance(certificate, Opaque) and certificate.sources == {"keys of the provider"}
                     and constraints.get("alg") == "RS256"
                     and constraints.get("iss") == self.trust["issuer"]
                     and constraints.get("aud") == self.trust["audience"]
                     and set(constraints) == {"cert", "alg", "iss", "aud"}
                     and isinstance(a[0], Opaque) and a[0].sources == {"header.authorization"})
            # A check against anything else proves nothing: the attacker may well pass it.
            valid = request.genuine if sound else request.fact("token passes an insufficient check")
            return (valid, Opaque("token header", {"token"}), Claims(z3.BoolVal(True)))
        if name == "io.jwt.decode":
            return (Opaque("token header", {"token"}), Claims(z3.BoolVal(True)), Opaque("signature", {"token"}))
        if name == "is_number" and isinstance(a[0], Claims) and a[0].at == ("exp",):
            return request.expires
        raise Unsupported(f"{name}({', '.join(map(repr, a))})")
