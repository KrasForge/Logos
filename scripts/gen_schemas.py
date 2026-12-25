"""Writes schemas/*.json. The schemas are the contract; this file only keeps them consistent."""

import json
from pathlib import Path

DIGEST = {"type": "string", "pattern": "^sha256:[0-9a-f]{64}$"}
MEASUREMENT = {"type": "string", "pattern": "^(sha256:[0-9a-f]{64}|sha384:[0-9a-f]{96})$"}
REPORT_DATA = {"type": "string", "pattern": "^(sha256:[0-9a-f]{64}|[0-9a-f]{64}|[0-9a-f]{128})$"}
TLP_LEVEL = {"enum": ["CLEAR", "GREEN", "AMBER", "AMBER+STRICT", "RED", "TLP:CLEAR", "TLP:GREEN", "TLP:AMBER", "TLP:AMBER+STRICT", "TLP:RED"]}
SIG_ALG = {"enum": ["ed25519", "ecdsa_p256", "ecdsa_p384", "rsa_pss_sha256", "rsa_pkcs1v15_sha256"]}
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
        "logos.steganos-check-v1", ["name", "kind"],
        name=NAME,
        kind={"enum": ["tdx_quote", "sev_snp_quote", "zktls_presentation", "zk_proof_receipt", "tlp_disclosure", "attested_bundle"]},
        profile={"enum": ["production", "development"]},
        verified_at={"type": "string"},
        trust_roots=obj(
            [],
            pinned_keys={"type": "array", "items": obj(
                ["key_id"],
                key_id=NAME,
                algorithm=SIG_ALG,
                public_key_pem={"type": "string"},
                cert_pem={"type": "string"},
                role={"enum": ["hardware_root", "notary", "zk_verifier", "any"]},
                self_signed={"type": "boolean"},
                test_only={"type": "boolean"},
            )},
            pinned_measurements={"type": "array", "items": MEASUREMENT},
            pinned_image_digests={"type": "array", "items": DIGEST},
            pinned_vk_digests={"type": "array", "items": DIGEST},
            server_ca_pems={"type": "array", "items": {"type": "string"}},
            allow_self_signed={"type": "boolean"},
        ),
        tee_quote=obj(
            ["platform", "measurement_digest", "inputs_commitment", "verdict_digest", "report_data", "key_id", "signature_b64"],
            platform={"enum": ["intel_tdx", "amd_sev_snp"]},
            quote_version={"type": "integer", "minimum": 1},
            measurement_digest=MEASUREMENT,
            image_digest=DIGEST,
            inputs_commitment=DIGEST,
            verdict_digest=DIGEST,
            report_data=REPORT_DATA,
            key_id=NAME,
            signature_b64={"type": "string", "minLength": 1},
            endorsement_cert_pem={"type": "string"},
            cert_chain_pem={"type": "array", "items": {"type": "string"}},
            tcb_version={"type": "string"},
            debug_disabled={"type": "boolean"},
            nonce={"type": "string"},
        ),
        zktls_presentation=obj(
            ["notary_key_id", "notary_signature_b64", "server_name", "transcript"],
            notary_key_id=NAME,
            notary_public_key_pem={"type": "string"},
            notary_cert_pem={"type": "string"},
            notary_cert_chain_pem={"type": "array", "items": {"type": "string"}},
            notary_signature_b64={"type": "string", "minLength": 1},
            server_name=NAME,
            server_cert_chain_pem={"type": "array", "items": {"type": "string"}},
            server_cert_sha256=DIGEST,
            session_timestamp={"type": "string"},
            transcript=obj(
                ["total_length", "transcript_commitment", "spans"],
                total_length={"type": "integer", "minimum": 1},
                transcript_commitment=DIGEST,
                direction={"enum": ["recv", "sent", "both"]},
                redaction_mask={"type": "array", "items": {"type": "array", "minItems": 2, "maxItems": 2, "items": {"type": "integer", "minimum": 0}}},
                spans={"type": "array", "minItems": 1, "items": obj(
                    ["start", "end", "redacted"],
                    start={"type": "integer", "minimum": 0},
                    end={"type": "integer", "minimum": 1},
                    redacted={"type": "boolean"},
                    revealed_bytes_b64={"type": "string"},
                    revealed_text={"type": "string"},
                    commitment=DIGEST,
                )},
            ),
        ),
        zk_proof_receipt=obj(
            ["proof_system", "circuit_id", "vk_digest", "public_inputs", "public_inputs_digest", "proof_digest", "verified", "verifier_key_id", "verifier_signature_b64"],
            proof_system=NAME,
            circuit_id=NAME,
            vk_digest=DIGEST,
            public_inputs={"type": ["object", "array"]},
            public_inputs_digest=DIGEST,
            proof_digest=DIGEST,
            proof_bytes_b64={"type": "string"},
            verified={"type": "boolean"},
            verifier_key_id=NAME,
            verifier_public_key_pem={"type": "string"},
            verifier_cert_pem={"type": "string"},
            verifier_cert_chain_pem={"type": "array", "items": {"type": "string"}},
            verifier_signature_b64={"type": "string", "minLength": 1},
        ),
        tlp_disclosure=obj(
            ["target_tlp", "disclosed_spans"],
            target_tlp=TLP_LEVEL,
            bundle_mode={"enum": ["redacted_attested", "aggregate_only", "standard"]},
            disclosed_spans={"type": "array", "items": obj(
                ["span_id", "source_tlp"],
                span_id=NAME,
                source_tlp=TLP_LEVEL,
                redacted={"type": "boolean"},
                body={"type": ["string", "null"]},
                body_b64={"type": ["string", "null"]},
                commitment=DIGEST,
            )},
            bundle_payload={"type": ["object", "array", "string", "null"]},
            sensitive_fingerprints={"type": "array", "items": obj(
                ["span_id", "source_tlp"],
                span_id=NAME,
                source_tlp=TLP_LEVEL,
                plaintext={"type": "string"},
                sha256=DIGEST,
            )},
        ),
        extra={"allOf": [
            {"if": {"properties": {"kind": {"enum": ["tdx_quote", "sev_snp_quote"]}}}, "then": {"required": ["tee_quote", "trust_roots"]}},
            {"if": {"properties": {"kind": {"const": "zktls_presentation"}}}, "then": {"required": ["zktls_presentation", "trust_roots"]}},
            {"if": {"properties": {"kind": {"const": "zk_proof_receipt"}}}, "then": {"required": ["zk_proof_receipt", "trust_roots"]}},
            {"if": {"properties": {"kind": {"const": "tlp_disclosure"}}}, "then": {"required": ["tlp_disclosure"]}},
            {"if": {"properties": {"kind": {"const": "attested_bundle"}}}, "then": {
                "required": ["tlp_disclosure", "trust_roots"],
                "anyOf": [{"required": ["tee_quote"]}, {"required": ["zktls_presentation"]}, {"required": ["zk_proof_receipt"]}],
            }},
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
        subject=obj(["id", "kind", "digest", "files"], id=NAME, kind={"enum": ["tla", "model", "smt", "policy", "lean", "datalog", "optimization", "steganos"]},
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
