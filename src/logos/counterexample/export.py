"""Turns a counterexample into something another repository can run."""

from __future__ import annotations

import hashlib
import json
import re
from collections.abc import Callable
from typing import Any

from ..contracts import COUNTEREXAMPLE, LogosError, canonical, validate
from . import identity, shrink

TRANSCRIPT = "laplace.fault-transcript-v1"
#: Patterns required by Laplace's ``schemas/laplace.fault-transcript-v1.json`` and ``aether/transcript.py``.
LAPLACE_WHEN = re.compile(r'^(at \d+[a-z]+|msg \d+>\d+ \d+|disk \d+ (write|fsync|rename|create|unlink) \d+|say (\d+|\*) \d+ "[^"\n]{1,47}")$')
LAPLACE_DO = re.compile(r"^((cut|heal|power|kill|pause|skew|slow|delay|reseed) [-+*>0-9a-z ]{1,60}|drop|dup)$")


def changes(before: dict[str, Any], after: dict[str, Any]) -> dict[str, Any]:
    """What a step changed: variable -> new value, or for a record or function only the keys that differ."""
    found: dict[str, Any] = {}
    for name, value in after.items():
        old = before.get(name)
        if value == old:
            continue
        same = isinstance(value, dict) and isinstance(old, dict) and value.keys() == old.keys() and "set" not in value
        found[name] = {k: v for k, v in value.items() if v != old[k]} if same and isinstance(old, dict) else value
    return found


def _events(run: dict[str, Any]) -> list[dict[str, Any]]:
    steps = run["steps"]
    return [{"seq": n, "op": after["action"], "changes": changes(before["state"], after["state"])}
            for n, (before, after) in enumerate(zip(steps, steps[1:], strict=False), 1)]


def _laplace_digest(body: dict[str, Any]) -> str:
    """SHA-256 of sorted, compact, ASCII JSON without ``digest`` (matches Laplace ``aether/transcript.py``)."""
    raw = json.dumps({k: v for k, v in body.items() if k != "digest"}, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()
    return "sha256:" + hashlib.sha256(raw).hexdigest()


def _fault_steps(run: dict[str, Any], binding: dict[str, Any] | None = None) -> list[dict[str, str]]:
    """Translate counterexample actions into Laplace ``{"when", "do"}`` fault steps."""
    steps: list[dict[str, str]] = []
    if binding is not None:
        counts: dict[str, int] = {}
        for s in run["steps"]:
            name = s["action"]
            if name is None:
                continue
            counts[name] = counts.get(name, 0) + 1
            for template in binding.get("actions", {}).get(name) or []:
                values = {**s["state"], "n": counts[name], "step": s["index"]}
                try:
                    step = {"when": template["when"].format(**values), "do": template["do"].format(**values)}
                except KeyError as error:
                    raise LogosError("INVALID_DOCUMENT", f"binding for {name} references missing state key {error}") from None
                if not LAPLACE_WHEN.match(step["when"]) or not LAPLACE_DO.match(step["do"]):
                    raise LogosError("INVALID_DOCUMENT", f"invalid Laplace fault step: {step}")
                if step not in steps:
                    steps.append(step)
        return steps

    disk_writes = 0
    for idx, s in enumerate(run["steps"][1:], 1):
        action = (s["action"] or "").strip()
        low = action.lower()
        if any(k in low for k in ("writedata", "writeheader", "writesuper", "write")):
            disk_writes += 1
        fault: dict[str, str] | None = None
        if "power" in low:
            when = f"disk 1 write {disk_writes}" if disk_writes > 0 else f"at {idx}s"
            fault = {"when": when, "do": "power 1 for 1s"}
        elif any(k in low for k in ("crash", "kill", "die")):
            fault = {"when": f"at {idx}s", "do": "kill 1 for 1s"}
        elif any(k in low for k in ("pause", "stall", "freeze", "declarelost", "declare_lost")):
            fault = {"when": f"at {idx}s", "do": "pause 1 for 6s"}
        elif any(k in low for k in ("slow", "delay")):
            fault = {"when": f"at {idx}s", "do": "delay 1>2 by 1s for 1s"}
        elif any(k in low for k in ("partition", "disconnect")) or low == "cut":
            fault = {"when": f"at {idx}s", "do": "cut 1 2 for 5s"}
        elif any(k in low for k in ("heal", "reconnect")):
            fault = {"when": f"at {idx}s", "do": "heal 1 2"}
        elif "drop" in low:
            fault = {"when": f"msg 1>2 {idx}", "do": "drop"}
        elif "dup" in low:
            fault = {"when": f"msg 1>2 {idx}", "do": "dup"}
        elif "skew" in low:
            fault = {"when": f"at {idx}s", "do": "skew 1 +1s"}
        elif "reseed" in low:
            fault = {"when": f"at {idx}s", "do": "reseed 1"}
        if fault is not None and fault not in steps:
            steps.append(fault)
    return steps


def transcript(run: dict[str, Any], *, binding: dict[str, Any] | None = None, seed: int = 1) -> dict[str, Any]:
    """A ``laplace.fault-transcript-v1`` schedule validated against Laplace v3's schema.

    Carries Laplace's ``{"when", "do"}`` fault ``steps`` and canonical ASCII ``digest``, plus the model-level
    action ``events`` inside ``scenario`` for model-specific replays such as ``models/laplace/replay``.
    """
    steps = run["steps"]
    oracle = binding["properties"].get(run["property"], run["property"]) if binding and "properties" in binding else run["property"]
    scenario_name = binding["scenario"] if binding and "scenario" in binding else run["model"]
    scenario_run = list(binding["run"]) if binding and binding.get("run") else [f"logos-replay {run['model']}"]
    body: dict[str, Any] = {
        "schema": TRANSCRIPT,
        "scenario": {
            "name": scenario_name,
            "run": scenario_run,
            "initial": steps[0]["state"],
            "events": _events(run),
            "loop_to": run.get("loop_to"),
            "violated_state": steps[-1]["state"],
        },
        "seed": seed,
        "steps": _fault_steps(run, binding),
        "violation": {
            "oracle": oracle,
            "node": 0,
            "at_ns": 0,
            "text": f"{run['model']} violates {run['property']}",
        },
        "programs": [],
        "source": {
            "counterexample": run["digest"],
            "model": run["model"],
            "property": run["property"],
        },
    }
    body["digest"] = _laplace_digest(body)
    return body


def _name(run: dict[str, Any]) -> str:
    text = re.sub(r"(?<=[a-z0-9])(?=[A-Z])", "_", f"{run['model']}_{run['property']}")
    return re.sub(r"\W+", "_", text).strip("_").lower()


def pytest_module(run: dict[str, Any]) -> str:
    """A test that replays the schedule. The repository supplies ``logos_replay``: a fixture that maps actions to calls.

    ``logos_replay(schedule)`` performs each step on the real code and returns whether the property was violated.
    """
    text = json.dumps(run, indent=1, sort_keys=True)
    return f'''"""Generated by `logos trace --to pytest` from counterexample {run["digest"]}.

{run["model"]} violates {run["property"]} in {len(run["steps"]) - 1} steps. The real code must not.
"""

import json

import pytest

COUNTEREXAMPLE = json.loads(
    {json.dumps(text)}
)


@pytest.fixture
def logos_schedule():
    """[(action, what it changed in the model)], after the initial state."""
    steps = COUNTEREXAMPLE["steps"]
    return [
        (after["action"], {{k: v for k, v in after["state"].items() if before["state"].get(k) != v}})
        for before, after in zip(steps, steps[1:])
    ]


def test_{_name(run)}(logos_schedule, logos_replay):
    violated = logos_replay(logos_schedule)
    assert not violated, "the schedule breaks {run["property"]} in the real code as well"
'''


def scaffold(run: dict[str, Any]) -> dict[str, Any]:
    """For audit-core: a hypothesis with its preconditions and steps, to be written out as an exploit test there."""
    return {
        "title": f"{run['model']} violates {run['property']}",
        "status": "hypothesis",
        "evidence": {"tool": "logos", "counterexample": run["digest"], "minimal": run.get("minimal", False)},
        "preconditions": run["steps"][0]["state"],
        "steps": [{"step": e["seq"], "action": e["op"], "effect": e["changes"]} for e in _events(run)],
        "expectedViolation": {"property": run["property"], "state": run["steps"][-1]["state"]},
    }


def readable(run: dict[str, Any]) -> str:
    lines = [f"{run['model']} violates {run['property']} ({run['kind']}, {len(run['steps']) - 1} steps, {run['digest'][:19]})"]
    before: dict[str, Any] = {}
    for step in run["steps"]:
        shown = changes(before, step["state"])
        lines.append(f"{step['index']:>3} {step['action'] or 'initially'}: " + ", ".join(f"{k} = {canonical(v).decode()}" for k, v in shown.items()))
        before = step["state"]
    if run.get("loop_to") is not None:
        lines.append(f"    and again from step {run['loop_to']}")
    return "\n".join(lines)


FORMATS: dict[str, Callable[[dict[str, Any]], Any]] = {"text": readable, "pytest": pytest_module, "laplace": transcript, "audit-core": scaffold}


def export(document: dict[str, Any], target: str, *, minimize: bool = False) -> str:
    """``document``: a counterexample or a receipt that carries one."""
    run = document.get("counterexample") if document.get("contract") != COUNTEREXAMPLE else document
    if not run:
        raise LogosError("INVALID_DOCUMENT", "there is no counterexample in here")
    validate(run, COUNTEREXAMPLE)
    if run["digest"] != identity(run):
        raise LogosError("INVALID_DOCUMENT", "the counterexample does not have the digest it names")
    if minimize:
        run = shrink.shortcut(run)
    found = FORMATS[target](run)
    return found if isinstance(found, str) else json.dumps(found, indent=2) + "\n"
