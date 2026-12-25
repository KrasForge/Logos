import hashlib
import json

import jsonschema
import pytest

from logos import cli
from logos.contracts import LogosError
from logos.counterexample import export, identity, shrink, trace

#: Inline copy of Laplace v3's laplace.fault-transcript-v1 constraints (also cross-checked against Laplace checkout in integration test).
LAPLACE_SCHEMA = {
    "type": "object",
    "required": ["schema", "scenario", "seed", "steps", "violation", "programs", "digest"],
    "additionalProperties": False,
    "properties": {
        "schema": {"const": "laplace.fault-transcript-v1"},
        "scenario": {
            "type": "object",
            "required": ["name", "run"],
            "properties": {
                "name": {"type": "string"},
                "run": {"type": "array", "minItems": 1, "maxItems": 16, "items": {"type": "string"}},
            },
        },
        "seed": {"type": "integer", "minimum": 0},
        "steps": {
            "type": "array",
            "items": {
                "type": "object",
                "required": ["when", "do"],
                "additionalProperties": False,
                "properties": {
                    "when": {"type": "string", "pattern": export.LAPLACE_WHEN.pattern},
                    "do": {"type": "string", "pattern": export.LAPLACE_DO.pattern},
                },
            },
        },
        "violation": {
            "type": "object",
            "required": ["oracle", "node", "at_ns", "text"],
            "additionalProperties": False,
            "properties": {
                "oracle": {"type": "string"},
                "node": {"type": "integer", "minimum": 0},
                "at_ns": {"type": "integer", "minimum": 0},
                "text": {"type": "string"},
            },
        },
        "programs": {"type": "array"},
        "source": {
            "type": "object",
            "required": ["counterexample", "model", "property"],
            "additionalProperties": False,
            "properties": {
                "counterexample": {"type": "string", "pattern": "^sha256:[0-9a-f]{64}$"},
                "model": {"type": "string"},
                "property": {"type": "string"},
            },
        },
        "digest": {"type": "string", "pattern": "^sha256:[0-9a-f]{64}$"},
    },
}


def _check_laplace_digest(doc):
    body = {k: v for k, v in doc.items() if k != "digest"}
    expected = "sha256:" + hashlib.sha256(json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()).hexdigest()
    assert doc["digest"] == expected


def test_laplace_transcript_matches_v3_schema_and_digest():
    run = trace(
        "SuperblockRecovery", "CheckpointSurvives", "invariant",
        [
            (None, {"pc": "idle", "epoch": 0, "disk": {"superA": 0}}),
            ("Begin", {"pc": "data", "epoch": 1, "disk": {"superA": 0}}),
            ("WriteData", {"pc": "header", "epoch": 1, "disk": {"superA": 0}}),
            ("WriteSuper", {"pc": "quiesce", "epoch": 1, "disk": {"superA": 0}}),
            ("PowerCut", {"pc": "off", "epoch": 1, "disk": {"superA": 0}}),
        ],
        source="tlc", minimal=True,
    )
    doc = json.loads(export.export(run, "laplace"))
    jsonschema.Draft202012Validator(LAPLACE_SCHEMA).validate(doc)
    _check_laplace_digest(doc)
    assert doc["steps"] == [{"when": "disk 1 write 2", "do": "power 1 for 1s"}]
    assert doc["source"] == {"counterexample": run["digest"], "model": "SuperblockRecovery", "property": "CheckpointSurvives"}
    assert doc["violation"] == {"oracle": "CheckpointSurvives", "node": 0, "at_ns": 0, "text": "SuperblockRecovery violates CheckpointSurvives"}
    assert [e["op"] for e in doc["scenario"]["events"]] == ["Begin", "WriteData", "WriteSuper", "PowerCut"]


def test_laplace_transcript_with_explicit_binding():
    run = trace(
        "GenerationFencing", "NoZombieCommit", "invariant",
        [
            (None, {"generation": 0}),
            ("Place", {"generation": 1}),
            ("DeclareLost", {"generation": 1}),
            ("Commit", {"generation": 2}),
        ],
        source="tlc", minimal=True,
    )
    binding = {
        "model": "GenerationFencing",
        "scenario": "lease",
        "properties": {"NoZombieCommit": "fencing"},
        "run": ["node-a", "node-b"],
        "actions": {
            "Place": None,
            "DeclareLost": [
                {"when": 'say * 2 "committed gen={generation} "', "do": "slow it by 6s for 1s"},
                {"when": 'say * 3 "committed gen={generation} "', "do": "pause it for 6s"},
            ],
            "Commit": None,
        },
    }
    doc = export.transcript(run, binding=binding, seed=7)
    jsonschema.Draft202012Validator(LAPLACE_SCHEMA).validate(doc)
    _check_laplace_digest(doc)
    assert doc["seed"] == 7
    assert doc["scenario"]["name"] == "lease" and doc["scenario"]["run"] == ["node-a", "node-b"]
    assert doc["violation"]["oracle"] == "fencing"
    assert doc["steps"] == [
        {"when": 'say * 2 "committed gen=1 "', "do": "slow it by 6s for 1s"},
        {"when": 'say * 3 "committed gen=1 "', "do": "pause it for 6s"},
    ]
    with pytest.raises(LogosError, match="invalid Laplace fault step"):
        export.transcript(run, binding={**binding, "actions": {"Place": [{"when": "bad", "do": "nope"}]}})


@pytest.mark.integration
def test_laplace_transcript_validates_against_laplace_schema_file(checkout, tmp_path):
    laplace = checkout("Laplace")
    schema = json.loads((laplace / "schemas/laplace.fault-transcript-v1.json").read_text(encoding="utf-8"))
    run = trace(
        "SuperblockRecovery", "CheckpointSurvives", "invariant",
        [(None, {"x": 0}), ("WriteData", {"x": 1}), ("PowerCut", {"x": 2}), ("Crash", {"x": 3})],
        source="tlc", minimal=True,
    )
    doc = json.loads(export.export(run, "laplace"))
    jsonschema.Draft202012Validator(schema).validate(doc)
    _check_laplace_digest(doc)


def test_shortcut_excises_cycles_from_non_loop_traces():
    run = trace(
        "M", "deadlock_free", "deadlock",
        [(None, {"x": 0}), ("a", {"x": 1}), ("b", {"x": 2}), ("c", {"x": 1}), ("d", {"x": 3})],
        source="apalache", minimal=False,
    )
    shrunk = shrink.shortcut(run)
    assert [s["state"] for s in shrunk["steps"]] == [{"x": 0}, {"x": 1}, {"x": 3}]
    assert [s["index"] for s in shrunk["steps"]] == [0, 1, 2]
    assert shrunk["digest"] == identity(shrunk)


def test_shortcut_shortens_lasso_stem_and_overlap():
    # Stem has redundant cycle (0 -> 1 -> 0 -> 2), and prefix/cycle overlap at x=2 -> x=3 -> x=2.
    run = trace(
        "M", "Live", "liveness",
        [
            (None, {"x": 0}),
            ("step", {"x": 1}),
            ("back", {"x": 0}),
            ("enter", {"x": 2}),
            ("loop_a", {"x": 3}),
            ("enter", {"x": 2}),
        ],
        source="tlc", minimal=False, loop_to=4,
    )
    shrunk = shrink.shortcut(run)
    assert [s["state"] for s in shrunk["steps"]] == [{"x": 0}, {"x": 2}, {"x": 3}]
    assert shrunk["loop_to"] == 1
    assert shrunk["digest"] == identity(shrunk)


def test_minimize_with_oracle_shrinks_trace_lasso_and_witness():
    # 1. Multi-step trace: only steps carrying "bad" matter.
    run = trace(
        "M", "P", "invariant",
        [(None, {"s": "init"}), ("noise1", {"s": "n1"}), ("trigger", {"s": "bad"}), ("noise2", {"s": "n2"}), ("end", {"s": "boom"})],
        source="apalache", minimal=False,
    )
    shrunk, stats = shrink.minimize(run, check=lambda c: any(st["state"]["s"] == "bad" for st in c["steps"]) and c["steps"][-1]["state"]["s"] == "boom")
    assert [s["action"] for s in shrunk["steps"]] == [None, "trigger", "end"]
    assert shrunk["minimal"] is True and stats["from"] == 5 and stats["to"] == 3 and stats["runs"] > 0

    # 2. Single-step Z3/Datalog witness: drop irrelevant keys.
    witness = trace("Policy", "no_bypass", "witness", [(None, {"port": 8300, "unused_a": 1, "unused_b": 2, "src": "world"})], source="z3", minimal=False)
    min_w, w_stats = shrink.minimize(witness, check=lambda c: c["steps"][0]["state"].get("port") == 8300 and c["steps"][0]["state"].get("src") == "world")
    assert min_w["steps"][0]["state"] == {"port": 8300, "src": "world"}
    assert min_w["minimal"] is True and w_stats["from"] == 4 and w_stats["to"] == 2

    # 3. Lasso liveness trace with oracle.
    lasso = trace(
        "M", "Live", "liveness",
        [(None, {"x": 0}), ("s1", {"x": 1}), ("s2", {"x": 2}), ("c1", {"x": 3}), ("c2", {"x": 4})],
        source="tlc", minimal=False, loop_to=2,
    )
    min_l, l_stats = shrink.minimize(lasso, check=lambda c: c["loop_to"] is not None and any(st["state"]["x"] == 2 for st in c["steps"][c["loop_to"] :]))
    assert [s["state"]["x"] for s in min_l["steps"]] == [2]
    assert min_l["loop_to"] == 0 and min_l["minimal"] is True and l_stats["to"] == 1


def test_cli_trace_shrink_flag(tmp_path, capsys):
    run = trace("M", "P", "deadlock", [(None, {"x": 0}), ("a", {"x": 1}), ("b", {"x": 0}), ("c", {"x": 2})], source="apalache")
    path = tmp_path / "ce.json"
    path.write_text(json.dumps(run), encoding="utf-8")
    assert cli.main(["trace", str(path), "--shrink", "--to", "laplace"]) == 0
    doc = json.loads(capsys.readouterr().out)
    assert doc["schema"] == "laplace.fault-transcript-v1"
    assert [e["op"] for e in doc["scenario"]["events"]] == ["c"]
