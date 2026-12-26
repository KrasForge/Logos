"""ADR-0022 Verified ``logos.witness-v1`` -> ``laplace.schedule-v1`` Bridge (LAPLACE-302).

Converts normalized ``logos.witness-v1`` (``witness_kind: "state_trace"``) counterexamples
directly into canonical ``laplace.schedule-v1`` deterministic fault/preemption schedules
with zero manual translation, enforcing strict JSON Schema validation and fail-closed
rejection of non-``state_trace`` witnesses.
"""

from __future__ import annotations

import re
from collections.abc import Mapping
from typing import Any

import jsonschema

from .. import __version__
from ..contracts import WITNESS, LogosError, digest, validate
from ..kernel.sandbox import bindings_sha256, compute_solver_digests
from ..receipt import BOUNDED, Backend, Outcome, Subject, claim, issue

LAPLACE_SCHEDULE_SCHEMA_ID = "https://krasforge.local/schemas/laplace.schedule-v1.json"
LAPLACE_SCHEDULE_CONTRACT = "laplace.schedule-v1"
DEFAULT_MASTER_SEED = 20261226
DEFAULT_VIRTUAL_CLOCK_START_NS = 1_766_707_200_000_000_000
DEFAULT_QUANTUM_RBC = 5000
DEFAULT_X_SCRAMBLE_MODE = "seeded_splitmix64"

VALID_X_SCRAMBLE_MODES = frozenset({"seeded_splitmix64", "alternating_0xAAAA5555", "disabled"})

LAPLACE_SCHEDULE_SCHEMA: dict[str, Any] = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "$id": LAPLACE_SCHEDULE_SCHEMA_ID,
    "title": LAPLACE_SCHEDULE_CONTRACT,
    "type": "object",
    "additionalProperties": False,
    "required": [
        "$schema",
        "schema",
        "schedule_id",
        "origin_witness_ref",
        "master_seed",
        "virtual_clock_start_ns",
        "quantum_rbc",
        "x_scramble_mode",
        "events",
        "schedule_sha256",
    ],
    "properties": {
        "$schema": {"const": LAPLACE_SCHEDULE_SCHEMA_ID},
        "schema": {"const": LAPLACE_SCHEDULE_CONTRACT},
        "schedule_id": {"type": "string", "minLength": 1, "maxLength": 200},
        "origin_witness_ref": {
            "type": "string",
            "pattern": r"^logos\.witness-v1://sha256:[0-9a-f]{64}$",
        },
        "master_seed": {"type": "integer", "minimum": 0},
        "virtual_clock_start_ns": {"type": "integer", "minimum": 0},
        "quantum_rbc": {"type": "integer", "minimum": 1},
        "x_scramble_mode": {"enum": sorted(VALID_X_SCRAMBLE_MODES)},
        "events": {
            "type": "array",
            "minItems": 1,
            "items": {
                "oneOf": [
                    {
                        "type": "object",
                        "additionalProperties": False,
                        "required": ["at_epoch", "kind", "tid", "until_symbol"],
                        "properties": {
                            "at_epoch": {"type": "integer", "minimum": 0},
                            "kind": {"const": "thread_pin"},
                            "tid": {"type": "integer", "minimum": 1},
                            "until_symbol": {"type": "string", "minLength": 1, "maxLength": 200},
                            "action": {"type": "string", "minLength": 1, "maxLength": 200},
                        },
                    },
                    {
                        "type": "object",
                        "additionalProperties": False,
                        "required": ["at_epoch", "kind", "tid", "syscall", "action"],
                        "properties": {
                            "at_epoch": {"type": "integer", "minimum": 0},
                            "kind": {"const": "syscall_fault"},
                            "tid": {"type": "integer", "minimum": 1},
                            "syscall": {"type": "string", "minLength": 1, "maxLength": 100},
                            "action": {
                                "enum": [
                                    "partial_bytes",
                                    "eintr",
                                    "eagain",
                                    "enospc",
                                    "eio",
                                    "econnreset",
                                    "drop_fsync",
                                ]
                            },
                            "bytes": {"type": "integer", "minimum": 0},
                            "errno": {"type": "integer", "minimum": 0},
                            "sector": {"type": "string", "minLength": 1, "maxLength": 100},
                        },
                    },
                    {
                        "type": "object",
                        "additionalProperties": False,
                        "required": ["at_epoch", "kind", "assert_post_recovery"],
                        "properties": {
                            "at_epoch": {"type": "integer", "minimum": 0},
                            "kind": {"const": "power_cut_drop_unflushed"},
                            "assert_post_recovery": {"type": "string", "minLength": 1, "maxLength": 200},
                            "tear_sector": {"type": ["string", "null"]},
                            "durable_epoch": {"type": "integer", "minimum": 0},
                            "floor_epoch": {"type": "integer", "minimum": 0},
                        },
                    },
                ]
            },
        },
        "schedule_sha256": {
            "type": "string",
            "pattern": r"^sha256:[0-9a-f]{64}$",
        },
    },
}

_SCHEDULE_VALIDATOR = jsonschema.Draft202012Validator(LAPLACE_SCHEDULE_SCHEMA)

_ACTION_TO_SYMBOL: dict[str, str] = {
    "begin": "snapshot_store_begin",
    "clear": "snapshot_store_clear",
    "writedata": "snapshot_writer_add_page",
    "write_data": "snapshot_writer_add_page",
    "writeheader": "snapshot_write_header",
    "write_header": "snapshot_write_header",
    "flushslot": "ab_store_barrier",
    "flush_slot": "ab_store_barrier",
    "writesuper": "ab_commit",
    "write_super": "ab_commit",
    "quiesce": "ab_store_barrier_quiesce",
    "reboot": "snapshot_store_load",
}

_PROPERTY_TO_ASSERT: dict[str, str] = {
    "checkpointsurvives": "superblock_generation_monotonic",
    "checkpoint_survives": "superblock_generation_monotonic",
    "neverolder": "superblock_generation_monotonic",
    "never_older": "superblock_generation_monotonic",
    "nevermixed": "superblock_slot_crc_consistent",
    "never_mixed": "superblock_slot_crc_consistent",
    "flush_before_superblock_commit": "superblock_generation_monotonic",
    "superblock_generation_monotonic": "superblock_generation_monotonic",
}


def _slug(raw: str) -> str:
    s = re.sub(r"(?<=[a-z0-9])(?=[A-Z])", "_", raw)
    s = re.sub(r"[^A-Za-z0-9_]+", "_", s).strip("_").lower()
    return s or "schedule"


def validate_laplace_schedule(schedule: Mapping[str, Any]) -> dict[str, Any]:
    """Validate a ``laplace.schedule-v1`` payload fail-closed against its JSON Schema."""
    doc = dict(schedule)
    error = jsonschema.exceptions.best_match(_SCHEDULE_VALIDATOR.iter_errors(doc))
    if error is not None:
        where = "/".join(map(str, error.absolute_path)) or "the document"
        raise LogosError("INVALID_DOCUMENT", f"not a {LAPLACE_SCHEDULE_CONTRACT}: {where}: {error.message[:400]}")
    expected = digest({k: v for k, v in doc.items() if k != "schedule_sha256"})
    if doc["schedule_sha256"] != expected:
        raise LogosError("INVALID_DOCUMENT", "laplace.schedule-v1 schedule_sha256 digest mismatch")
    return doc


def _assert_label(prop: str) -> str:
    key = prop.strip().lower()
    return _PROPERTY_TO_ASSERT.get(key, _slug(prop))


def _lower_step(
    *,
    action: str,
    state: Mapping[str, Any],
    at_epoch: int,
    prop: str,
    default_tid: int,
) -> dict[str, Any]:
    low = action.strip().lower()
    tid = int(state.get("tid", default_tid))
    if tid < 1:
        tid = default_tid

    if "power" in low or "crash" in low or state.get("fault_kind") == "power_cut_drop_unflushed":
        ev: dict[str, Any] = {
            "at_epoch": at_epoch,
            "kind": "power_cut_drop_unflushed",
            "assert_post_recovery": _assert_label(prop),
        }
        if "tear_sector" in state and (state["tear_sector"] is None or isinstance(state["tear_sector"], str)):
            ev["tear_sector"] = state["tear_sector"]
        if isinstance(state.get("durable"), int) and state["durable"] >= 0:
            ev["durable_epoch"] = int(state["durable"])
        if isinstance(state.get("floor"), int) and state["floor"] >= 0:
            ev["floor_epoch"] = int(state["floor"])
        return ev

    if ("flush" in low or "barrier" in low) and (
        state.get("barrier_active") is False
        or "skip" in low
        or "omit" in low
        or "drop" in low
        or "no_barrier" in low
    ):
        return {
            "at_epoch": at_epoch,
            "kind": "syscall_fault",
            "tid": tid,
            "syscall": str(state.get("syscall") or "fdatasync"),
            "action": "drop_fsync",
        }

    if "eintr" in low or state.get("fault_kind") == "eintr":
        return {
            "at_epoch": at_epoch,
            "kind": "syscall_fault",
            "tid": tid,
            "syscall": str(state.get("syscall") or "pwrite64"),
            "action": "eintr",
            "errno": int(state.get("errno", 4)),
        }

    if "enospc" in low or state.get("fault_kind") == "enospc":
        return {
            "at_epoch": at_epoch,
            "kind": "syscall_fault",
            "tid": tid,
            "syscall": str(state.get("syscall") or "pwrite64"),
            "action": "enospc",
            "errno": int(state.get("errno", 28)),
        }

    if "eio" in low or state.get("fault_kind") == "eio":
        return {
            "at_epoch": at_epoch,
            "kind": "syscall_fault",
            "tid": tid,
            "syscall": str(state.get("syscall") or "pwrite64"),
            "action": "eio",
            "errno": int(state.get("errno", 5)),
        }

    if (
        "partial" in low
        or "torn" in low
        or "evict" in low
        or state.get("fault_kind") == "partial_bytes"
        or isinstance(state.get("partial_bytes"), int)
    ):
        fault_ev: dict[str, Any] = {
            "at_epoch": at_epoch,
            "kind": "syscall_fault",
            "tid": tid,
            "syscall": str(state.get("syscall") or "pwrite64"),
            "action": "partial_bytes",
            "bytes": int(state.get("partial_bytes", 1536)),
        }
        sector = state.get("evicted_sector") or state.get("sector")
        if isinstance(sector, str) and sector:
            fault_ev["sector"] = sector
        return fault_ev

    symbol = str(state.get("symbol") or _ACTION_TO_SYMBOL.get(low) or _slug(action))
    return {
        "at_epoch": at_epoch,
        "kind": "thread_pin",
        "tid": tid,
        "until_symbol": symbol,
        "action": action,
    }


def export_witness_to_laplace_schedule(
    witness_v1: Mapping[str, Any],
    *,
    master_seed: int = DEFAULT_MASTER_SEED,
    quantum_rbc: int = DEFAULT_QUANTUM_RBC,
    virtual_clock_start_ns: int = DEFAULT_VIRTUAL_CLOCK_START_NS,
    x_scramble_mode: str = DEFAULT_X_SCRAMBLE_MODE,
) -> dict[str, Any]:
    """Convert a normalized ``logos.witness-v1`` (``state_trace``) directly into ``laplace.schedule-v1``.

    Fails closed with ``LogosError("INVALID_DOCUMENT", ...)`` if ``witness_v1`` is not a valid
    ``logos.witness-v1`` or if ``witness_kind != "state_trace"``.
    """
    if not isinstance(witness_v1, Mapping):
        raise LogosError("INVALID_DOCUMENT", "witness_v1 must be a JSON object")
    validated = validate(dict(witness_v1), WITNESS)
    kind = validated.get("witness_kind")
    if kind != "state_trace":
        raise LogosError(
            "INVALID_DOCUMENT",
            f"laplace.schedule-v1 export requires witness_kind='state_trace', got {kind!r}",
        )
    if master_seed < 0:
        raise LogosError("INVALID_DOCUMENT", f"master_seed must be >= 0, got {master_seed}")
    if quantum_rbc < 1:
        raise LogosError("INVALID_DOCUMENT", f"quantum_rbc must be >= 1, got {quantum_rbc}")
    if virtual_clock_start_ns < 0:
        raise LogosError("INVALID_DOCUMENT", f"virtual_clock_start_ns must be >= 0, got {virtual_clock_start_ns}")
    if x_scramble_mode not in VALID_X_SCRAMBLE_MODES:
        raise LogosError("INVALID_DOCUMENT", f"unsupported x_scramble_mode {x_scramble_mode!r}")

    steps = validated.get("steps") or []
    if not steps:
        raise LogosError("INVALID_DOCUMENT", "state_trace witness must contain at least one step")

    model_name = str(validated["model"])
    prop_name = str(validated["property"])
    witness_digest = str(validated["digest"])
    short_hash = witness_digest.removeprefix("sha256:")[:12]

    events: list[dict[str, Any]] = []
    last_epoch = 0
    for idx, step in enumerate(steps):
        action = step.get("action")
        state = step.get("state") or {}
        if action is None:
            continue
        raw_step_epoch = state.get("at_epoch")
        if isinstance(raw_step_epoch, int) and raw_step_epoch >= last_epoch:
            at_epoch = raw_step_epoch
        else:
            at_epoch = max(last_epoch + 1, idx)
        last_epoch = at_epoch
        events.append(
            _lower_step(
                action=str(action),
                state=state,
                at_epoch=at_epoch,
                prop=prop_name,
                default_tid=2,
            )
        )

    if not events:
        # Single-state initial-violation trace: pin initial entry and assert recovery invariant.
        init_state = steps[0].get("state") or {}
        events.append(
            {
                "at_epoch": 0,
                "kind": "thread_pin",
                "tid": int(init_state.get("tid", 1)) if int(init_state.get("tid", 1)) >= 1 else 1,
                "until_symbol": str(init_state.get("symbol") or _slug(model_name)),
            }
        )

    core: dict[str, Any] = {
        "$schema": LAPLACE_SCHEDULE_SCHEMA_ID,
        "schema": LAPLACE_SCHEDULE_CONTRACT,
        "schedule_id": f"sched_{_slug(model_name)}_{_slug(prop_name)}_{short_hash}",
        "origin_witness_ref": f"logos.witness-v1://{witness_digest}",
        "master_seed": int(master_seed),
        "virtual_clock_start_ns": int(virtual_clock_start_ns),
        "quantum_rbc": int(quantum_rbc),
        "x_scramble_mode": x_scramble_mode,
        "events": events,
    }
    schedule = {**core, "schedule_sha256": digest(core)}
    return validate_laplace_schedule(schedule)


def export_laplace_schedule_receipt(
    witness_v1: Mapping[str, Any],
    *,
    master_seed: int = DEFAULT_MASTER_SEED,
    quantum_rbc: int = DEFAULT_QUANTUM_RBC,
    virtual_clock_start_ns: int = DEFAULT_VIRTUAL_CLOCK_START_NS,
    x_scramble_mode: str = DEFAULT_X_SCRAMBLE_MODE,
) -> dict[str, Any]:
    """Export ``logos.witness-v1`` -> ``laplace.schedule-v1`` wrapped in a canonical ``logos.receipt-v1``."""
    input_dig = digest({"witness": dict(witness_v1) if isinstance(witness_v1, Mapping) else witness_v1, "master_seed": master_seed, "quantum_rbc": quantum_rbc})
    model_name = str(witness_v1.get("model", "laplace_schedule")) if isinstance(witness_v1, Mapping) else "laplace_schedule"

    def _run() -> Outcome:
        schedule = export_witness_to_laplace_schedule(
            witness_v1,
            master_seed=master_seed,
            quantum_rbc=quantum_rbc,
            virtual_clock_start_ns=virtual_clock_start_ns,
            x_scramble_mode=x_scramble_mode,
        )
        kinds = sorted({str(ev["kind"]) for ev in schedule["events"]})
        return Outcome(
            BOUNDED,
            bounds={"events": len(schedule["events"]), "event_kinds": kinds},
            claims=[
                claim("witness_state_trace_validated", BOUNDED),
                claim("laplace_schedule_v1_schema_valid", BOUNDED),
            ],
            statistics={"events": len(schedule["events"])},
            result={"schedule": schedule},
            solver_digests=compute_solver_digests(("z3",)),
            input_sha256=input_dig,
            bindings_sha256=bindings_sha256(),
        )

    return issue(
        Subject(model_name, "model", {"input_sha256": input_dig, "target": LAPLACE_SCHEDULE_CONTRACT}),
        Backend("logos-laplace-schedule-bridge", __version__, None, "in-process"),
        _run,
    )
