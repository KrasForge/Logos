"""Writes schemas/*.json. The schemas are the contract; this file only keeps them consistent."""

import json
from pathlib import Path

DIGEST = {"type": "string", "pattern": "^sha256:[0-9a-f]{64}$"}
NAME = {"type": "string", "minLength": 1, "maxLength": 300}
CONST = {"type": ["string", "integer", "number"]}
ROWS = {"type": "array", "items": {"type": "array", "minItems": 1, "items": CONST}}
RELATIONS = {"type": "object", "additionalProperties": ROWS}
STATUS = ["PROVEN_UNBOUNDED", "VERIFIED_BOUNDED", "REFUTED", "UNKNOWN_OR_TIMEOUT"]


def obj(required, /, **properties):
    return {"type": "object", "additionalProperties": False, "required": required, "properties": properties}


def contract(name, required, /, defs=None, extra=None, **properties):
    body = {
        "$schema": "https://json-schema.org/draft/2020-12/schema",
        "$id": f"https://github.com/KrasForge/Logos/schemas/{name}.json",
        "title": name,
        **obj(["contract", *required], contract={"const": name}, **properties),
        **(extra or {}),
    }
    if defs:
        body["$defs"] = defs
    return name, body


STEP = obj(["index", "action", "state"], index={"type": "integer", "minimum": 0},
           action={"type": ["string", "null"], "description": "null for the initial state"},
           state={"type": "object"})

SCHEMAS = dict([
    contract(
        "logos.model-v1", ["name", "variables", "init", "actions", "properties"],
        defs={"expr": {"description": "a literal, {\"var\": name} or {\"op\": operator, \"args\": [...]}", "oneOf": [
            {"type": ["string", "integer", "boolean"]},
            obj(["var"], var=NAME),
            obj(["op", "args"], op={"enum": ["and", "or", "not", "=>", "==", "!=", "<", "<=", ">", ">=", "+", "-", "*", "ite"]},
                args={"type": "array", "minItems": 1, "items": {"$ref": "#/$defs/expr"}}),
        ]}},
        name=NAME, description={"type": "string"},
        variables={"type": "object", "minProperties": 1, "propertyNames": {"pattern": "^[A-Za-z][A-Za-z0-9_]*$"},
                   "additionalProperties": {"oneOf": [
                       obj(["type"], type={"const": "bool"}),
                       obj(["type", "values"], type={"const": "enum"}, values={"type": "array", "minItems": 1, "uniqueItems": True, "items": {"type": "string"}}),
                       obj(["type", "min", "max"], type={"const": "int"}, min={"type": "integer"}, max={"type": "integer"}),
                   ]}},
        init={"description": "a predicate over the variables; every assignment that satisfies it is an initial state", "$ref": "#/$defs/expr"},
        actions={"type": "array", "items": obj(["name", "effect"], name=NAME, guard={"$ref": "#/$defs/expr"},
                                               effect={"type": "object", "additionalProperties": {"$ref": "#/$defs/expr"}})},
        terminal={"description": "states where having no successor is intended", "$ref": "#/$defs/expr"},
        properties={"type": "array", "items": {"oneOf": [
            obj(["name", "kind", "expr"], name=NAME, kind={"enum": ["invariant", "reachable"]}, expr={"$ref": "#/$defs/expr"}),
            obj(["name", "kind", "from", "expr"], name=NAME, kind={"const": "can_reach"}, expr={"$ref": "#/$defs/expr"},
                **{"from": {"description": "AG(from implies EF expr)", "$ref": "#/$defs/expr"}}),
        ]}},
        bounds=obj([], max_states={"type": "integer", "minimum": 1}, max_depth={"type": "integer", "minimum": 1}),
    ),
    contract(
        "logos.datalog-check-v1", ["name", "rules", "facts", "outputs", "expected"],
        name=NAME, rules={"type": "string", "minLength": 1}, facts=RELATIONS,
        outputs={"type": "array", "minItems": 1, "uniqueItems": True, "items": NAME}, expected=RELATIONS,
        observed={"type": "object", "description": "what other engines derived from the same input, by engine", "additionalProperties": RELATIONS},
        missing_mechanisms={"type": "object", "description": "outputs that mean 'a required mechanism is absent'",
                            "additionalProperties": obj(["kind", "message"], kind=NAME, message={"type": "string"})},
    ),
    contract(
        "logos.opt-problem-v1", ["name", "kind"],
        name=NAME, kind={"enum": ["cutset", "knapsack", "pareto"]},
        paths={"type": "array", "items": obj(["id", "elements"], id=NAME, elements={"type": "array", "uniqueItems": True, "items": NAME})},
        items={"type": "array", "items": obj(["id"], id=NAME, value={"type": "integer"}, cost={"type": "integer", "minimum": 0},
                                             scores={"type": "object", "additionalProperties": {"type": "number"}})},
        budget={"type": "integer", "minimum": 0},
        objectives={"type": "array", "minItems": 1, "items": obj(["key", "direction"], key=NAME, direction={"enum": ["max", "min"]})},
        exact_limit={"type": "integer", "minimum": 0, "description": "cutset: above this many candidates use the greedy approximation"},
        extra={"oneOf": [
            {"properties": {"kind": {"const": "cutset"}}, "required": ["paths"]},
            {"properties": {"kind": {"const": "knapsack"}}, "required": ["items", "budget"]},
            {"properties": {"kind": {"const": "pareto"}}, "required": ["items", "objectives"]},
        ]},
    ),
    contract(
        "logos.counterexample-v1", ["model", "property", "kind", "steps", "digest"],
        model=NAME, property=NAME,
        kind={"enum": ["invariant", "deadlock", "liveness", "unreachable", "witness", "relation"]},
        source=NAME, minimal={"type": "boolean", "description": "no shorter run violates the property"},
        loop_to={"type": ["integer", "null"], "description": "liveness: the last state goes back to this step"},
        steps={"type": "array", "minItems": 1, "items": STEP}, digest=DIGEST,
    ),
    contract(
        "logos.receipt-v1", ["receipt_id", "subject", "backend", "status", "bounds", "claims", "counterexample", "error", "issued_at", "duration_ms"],
        receipt_id=DIGEST,
        subject=obj(["id", "kind", "digest", "files"], id=NAME, kind={"enum": ["tla", "model", "smt", "policy", "lean", "datalog", "optimization"]},
                    digest=DIGEST, files={"type": "object", "additionalProperties": DIGEST}),
        backend=obj(["name", "version", "digest", "sandbox"], name=NAME, version={"type": "string"}, digest={"oneOf": [DIGEST, {"type": "null"}]},
                    sandbox={"enum": ["bwrap", "rlimit", "in-process"]}),
        status={"enum": STATUS},
        bounds={"type": ["object", "null"], "minProperties": 1},
        claims={"type": "array", "minItems": 0, "items": obj(["name", "status"], name={"type": "string", "minLength": 1}, status={"enum": STATUS}, detail={"type": "string"})},
        statistics={"type": "object"}, result={},
        counterexample={"oneOf": [{"$ref": "logos.counterexample-v1.json"}, {"type": "null"}]},
        error={"oneOf": [obj(["code", "message"], code={"type": "string", "pattern": "^[A-Z_]+$"}, message={"type": "string"}), {"type": "null"}]},
        issued_at={"type": "string"}, duration_ms={"type": "integer", "minimum": 0},
        extra={"allOf": [
            {"if": {"properties": {"status": {"const": "PROVEN_UNBOUNDED"}}}, "then": {"properties": {"bounds": {"type": "null"}, "error": {"type": "null"}, "counterexample": {"type": "null"}, "claims": {"minItems": 1}}}},
            {"if": {"properties": {"status": {"const": "VERIFIED_BOUNDED"}}}, "then": {"properties": {"bounds": {"type": "object"}, "error": {"type": "null"}, "counterexample": {"type": "null"}, "claims": {"minItems": 1}}}},
            {"if": {"properties": {"status": {"const": "REFUTED"}}}, "then": {"properties": {"counterexample": {"type": "object"}}}},
            {"if": {"properties": {"status": {"const": "UNKNOWN_OR_TIMEOUT"}}}, "then": {"properties": {"error": {"type": "object"}}}},
        ]},
    ),
    contract(
        "logos.binding-v1", ["bindings"],
        bindings={"type": "array", "minItems": 1, "items": obj(
            ["id", "proof", "upstream"], id=NAME,
            proof={"type": "object", "minProperties": 1, "description": "path in this repository -> digest", "additionalProperties": DIGEST},
            upstream={"type": "array", "minItems": 1, "items": obj(
                ["repo", "commit", "files"], repo=NAME, commit={"type": "string", "pattern": "^[0-9a-f]{40}$"},
                files={"type": "object", "minProperties": 1, "additionalProperties": DIGEST})},
        )},
    ),
])

if __name__ == "__main__":
    out = Path(__file__).parent.parent / "schemas"
    for name, body in SCHEMAS.items():
        (out / f"{name}.json").write_text(json.dumps(body, indent=2) + "\n")
