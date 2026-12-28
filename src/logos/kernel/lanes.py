"""Two-Lane ``:8300`` Resource & Concurrency Scheduler (ADR-0021 LOGOS-221).

Separates:
- **Fast Interactive / CI Lane**: ``<= 256 MiB``, ``<= 1,500 ms``, up to ``2`` concurrent calls,
  **never blocks on** ``heavy_solver.flock``.
- **Heavy Batch Solver Lane**: fenced inside ``oikos-solvers.slice`` (``5,120 MiB`` on ``compact``
  16 GB hosts, ``20 GiB`` on ``workstation`` hosts), **must acquire** configurable
  ``heavy_solver.flock`` (default ``/run/oikos/locks/heavy_solver.flock``), emitting
  ``aristoteles.oikos.heavy_solver_flock_wait_ms`` in zero-content ADR-0014 ``_meta.traceparent``
  spans.

Also provides a ``< 2 KiB`` spill artifact writer (default ``.praxis/artifacts/<sha256>``).
"""

from __future__ import annotations

import contextlib
import fcntl
import os
import tempfile
import threading
import time
from collections.abc import Callable, Iterator, Mapping
from dataclasses import dataclass
from enum import StrEnum
from pathlib import Path
from typing import Any, TypeVar

from ..contracts import LogosError, canonical, digest
from ..mcp.tracing import OUTCOME_OK, OUTCOME_TOOL_ERROR, Span, Tracer, register_allowed_attribute

register_allowed_attribute("aristoteles.oikos.heavy_solver_flock_wait_ms", kind="int")
register_allowed_attribute("aristoteles.oikos.solver_lane", kind="str")
register_allowed_attribute("aristoteles.oikos.slice", kind="str")

T = TypeVar("T")

DEFAULT_FLOCK_PATH = Path("/run/oikos/locks/heavy_solver.flock")
FLOCK_PATH_ENV = "LOGOS_HEAVY_SOLVER_FLOCK"
HOST_PROFILE_ENV = "LOGOS_HOST_PROFILE"
OIKOS_SLICE_NAME = "oikos-solvers.slice"

FAST_LANE_MEMORY_MIB = 256
FAST_LANE_TIMEOUT_MS = 1500
FAST_LANE_MAX_CONCURRENT = 2

HEAVY_COMPACT_MEMORY_MIB = 5120
HEAVY_WORKSTATION_MEMORY_MIB = 20480  # 20 GiB

SPILL_THRESHOLD_BYTES = 2048

FAST_OPERATIONS = frozenset({
    "check_arch",
    "check-arch",
    "souffle_aot",
    "inbox_triage",
    "rank_inbox_blockers",
    "plan_cycle",
    "filter_vacancies",
    "highs_small",
    "z3_single_guard",
    "emit_rdl",
    "bitemporal_kg",
})

HEAVY_OPERATIONS = frozenset({
    "tlc",
    "apalache",
    "symbiyosys",
    "sby",
    "eqy",
    "lean",
    "lean4export",
    "bitwuzla",
    "highs_parallel_milp",
    "z3_policy_proof",
    "hw_formal_lec",
})


class Lane(StrEnum):
    """Execution lane classification for ``:8300`` solver admission."""

    FAST = "fast"
    HEAVY = "heavy"


@dataclass(frozen=True)
class LaneConfig:
    """Resource and concurrency limits for Fast vs Heavy solver lanes."""

    host_profile: str = "compact"  # "compact" (5,120 MiB) | "workstation" (20,480 MiB)
    fast_memory_mib: int = FAST_LANE_MEMORY_MIB
    fast_timeout_ms: int = FAST_LANE_TIMEOUT_MS
    fast_max_concurrent: int = FAST_LANE_MAX_CONCURRENT
    heavy_slice: str = OIKOS_SLICE_NAME
    heavy_compact_memory_mib: int = HEAVY_COMPACT_MEMORY_MIB
    heavy_workstation_memory_mib: int = HEAVY_WORKSTATION_MEMORY_MIB
    heavy_flock_path: Path | None = None
    heavy_slots: int = 1

    @property
    def heavy_memory_mib(self) -> int:
        if self.host_profile == "workstation":
            return self.heavy_workstation_memory_mib
        return self.heavy_compact_memory_mib

    def resolved_flock_path(self) -> Path:
        if self.heavy_flock_path is not None:
            return self.heavy_flock_path
        if env_path := os.environ.get(FLOCK_PATH_ENV):
            return Path(env_path)
        return DEFAULT_FLOCK_PATH


@dataclass(frozen=True)
class LaneExecutionMetrics:
    """Zero-content telemetry recorded for a scheduled solver call."""

    lane: Lane
    operation: str
    wall_ms: int
    heavy_flock_wait_ms: int
    memory_cap_mib: int
    timeout_ms: int | None
    slice_name: str
    flock_path: str | None
    span: Span | None = None


def classify_lane(
    operation: str,
    *,
    variable_count: int = 0,
    estimated_ms: int = 0,
) -> Lane:
    """Route an operation to the Fast Interactive/CI Lane or Heavy Batch Solver Lane."""
    op = operation.strip().lower()
    if op in HEAVY_OPERATIONS:
        return Lane.HEAVY
    if variable_count > 5000 or estimated_ms > FAST_LANE_TIMEOUT_MS:
        return Lane.HEAVY
    if op in FAST_OPERATIONS:
        return Lane.FAST
    return Lane.HEAVY


class SpillArtifactWriter:
    """Writes payloads > 2 KiB to ``.praxis/artifacts/<sha256>`` and returns sub-2 KiB summaries."""

    def __init__(self, artifact_dir: Path | None = None, *, threshold_bytes: int = SPILL_THRESHOLD_BYTES) -> None:
        self.artifact_dir = artifact_dir or (Path.cwd() / ".praxis" / "artifacts")
        self.threshold_bytes = threshold_bytes

    def write(self, payload: Mapping[str, Any]) -> dict[str, Any]:
        """Return ``payload`` directly if ``<= 2048`` bytes, else spill and return a compact summary."""
        raw = canonical(payload)
        size = len(raw)
        if size <= self.threshold_bytes:
            return dict(payload)

        sha = digest(raw)
        hex_id = sha.removeprefix("sha256:")
        self.artifact_dir.mkdir(parents=True, exist_ok=True)
        target = self.artifact_dir / hex_id
        if not target.exists():
            draft = target.with_name(f".{hex_id}.{os.getpid()}.{threading.get_ident()}.tmp")
            draft.write_bytes(raw)
            draft.replace(target)

        summary: dict[str, Any] = {
            "spilled": sha,
            "artifact_path": str(target),
            "bytes": size,
        }
        for key in ("contract", "schema", "receipt_id", "status", "pack_id", "wall_ms", "heavy_flock_wait_ms"):
            if key in payload:
                summary[key] = payload[key]
        if isinstance(payload.get("error"), Mapping):
            err = payload["error"]
            summary["error"] = {
                "code": str(err.get("code", "ERROR")),
                "message": str(err.get("message", ""))[:240],
            }
        if isinstance(payload.get("violations"), list):
            summary["violation_count"] = len(payload["violations"])
        if len(canonical(summary)) > self.threshold_bytes:
            # Trim aggressively to guarantee strict < 2 KiB MCP wire budget
            summary = {
                "spilled": sha,
                "bytes": size,
                "status": payload.get("status", "UNKNOWN_OR_TIMEOUT"),
            }
        return summary


class TwoLaneScheduler:
    """Two-lane ``:8300`` scheduler with non-blocking Fast Lane and ``flock``-serialized Heavy Lane."""

    def __init__(
        self,
        config: LaneConfig | None = None,
        *,
        tracer: Tracer | None = None,
        spill_writer: SpillArtifactWriter | None = None,
    ) -> None:
        self.config = config or LaneConfig(host_profile=os.environ.get(HOST_PROFILE_ENV, "compact"))
        self.tracer = tracer
        self.spill_writer = spill_writer or SpillArtifactWriter()
        self._fast_sem = threading.BoundedSemaphore(self.config.fast_max_concurrent)
        self._heavy_sem = threading.BoundedSemaphore(max(1, self.config.heavy_slots))
        self._state_lock = threading.Lock()
        self.active_fast = 0
        self.active_heavy = 0
        self.max_concurrent_fast = 0
        self.max_concurrent_heavy = 0

    def _open_flock_fd(self) -> tuple[int, Path]:
        target = self.config.resolved_flock_path()
        try:
            target.parent.mkdir(parents=True, exist_ok=True)
            fd = os.open(target, os.O_CREAT | os.O_RDWR, 0o600)
            return fd, target
        except OSError:
            if self.config.heavy_flock_path is not None:
                raise
            # Unprivileged container/dev host where /run/oikos/locks is not writable: fall back cleanly
            fallback_dir = Path(tempfile.gettempdir()) / "logos-oikos-locks"
            fallback_dir.mkdir(parents=True, exist_ok=True)
            fallback = fallback_dir / "heavy_solver.flock"
            fd = os.open(fallback, os.O_CREAT | os.O_RDWR, 0o600)
            return fd, fallback

    @contextlib.contextmanager
    def acquire_fast(self) -> Iterator[int]:
        """Acquire a Fast Lane worker slot (never touches ``heavy_solver.flock``)."""
        self._fast_sem.acquire()
        with self._state_lock:
            self.active_fast += 1
            self.max_concurrent_fast = max(self.max_concurrent_fast, self.active_fast)
        try:
            yield 0
        finally:
            with self._state_lock:
                self.active_fast -= 1
            self._fast_sem.release()

    @contextlib.contextmanager
    def acquire_heavy(self) -> Iterator[tuple[int, str]]:
        """Acquire Heavy Lane slot + OS ``fcntl.flock`` on ``heavy_solver.flock``, returning wait ms."""
        wait_start = time.monotonic()
        self._heavy_sem.acquire()
        fd: int | None = None
        locked_path: Path | None = None
        try:
            fd, locked_path = self._open_flock_fd()
            fcntl.flock(fd, fcntl.LOCK_EX)
            wait_ms = int((time.monotonic() - wait_start) * 1000)
            with self._state_lock:
                self.active_heavy += 1
                self.max_concurrent_heavy = max(self.max_concurrent_heavy, self.active_heavy)
            try:
                yield wait_ms, str(locked_path)
            finally:
                with self._state_lock:
                    self.active_heavy -= 1
        finally:
            if fd is not None:
                with contextlib.suppress(OSError):
                    fcntl.flock(fd, fcntl.LOCK_UN)
                with contextlib.suppress(OSError):
                    os.close(fd)
            self._heavy_sem.release()

    def execute(
        self,
        lane: Lane,
        operation: str,
        fn: Callable[[], T],
        *,
        traceparent: str | None = None,
        custody_class: str | None = None,
        enforce_fast_timeout: bool = False,
    ) -> tuple[T, LaneExecutionMetrics]:
        """Run ``fn`` in the requested lane, measuring wait/wall times and emitting ADR-0014 spans."""
        start_ns = time.time_ns()
        started = time.monotonic()
        flock_wait_ms = 0
        flock_used: str | None = None
        outcome = OUTCOME_OK
        error_code: str | None = None

        try:
            if lane == Lane.FAST:
                with self.acquire_fast():
                    result = fn()
                wall_ms = int((time.monotonic() - started) * 1000)
                if enforce_fast_timeout and wall_ms > self.config.fast_timeout_ms:
                    raise LogosError(
                        "TIMEOUT",
                        f"fast lane operation {operation!r} exceeded {self.config.fast_timeout_ms} ms ({wall_ms} ms)",
                    )
            else:
                with self.acquire_heavy() as (wait_ms, lock_path):
                    flock_wait_ms = wait_ms
                    flock_used = lock_path
                    result = fn()
                wall_ms = int((time.monotonic() - started) * 1000)
        except Exception as exc:
            outcome = OUTCOME_TOOL_ERROR
            error_code = exc.code if isinstance(exc, LogosError) else type(exc).__name__
            wall_ms = int((time.monotonic() - started) * 1000)
            self._emit_span(
                lane=lane,
                operation=operation,
                outcome=outcome,
                flock_wait_ms=flock_wait_ms,
                traceparent=traceparent,
                custody_class=custody_class,
                error_code=error_code,
                start_ns=start_ns,
            )
            raise

        span = self._emit_span(
            lane=lane,
            operation=operation,
            outcome=outcome,
            flock_wait_ms=flock_wait_ms,
            traceparent=traceparent,
            custody_class=custody_class,
            error_code=None,
            start_ns=start_ns,
        )
        metrics = LaneExecutionMetrics(
            lane=lane,
            operation=operation,
            wall_ms=wall_ms,
            heavy_flock_wait_ms=flock_wait_ms,
            memory_cap_mib=self.config.fast_memory_mib if lane == Lane.FAST else self.config.heavy_memory_mib,
            timeout_ms=self.config.fast_timeout_ms if lane == Lane.FAST else None,
            slice_name="fast-interactive" if lane == Lane.FAST else self.config.heavy_slice,
            flock_path=flock_used,
            span=span,
        )
        return result, metrics

    def _emit_span(
        self,
        *,
        lane: Lane,
        operation: str,
        outcome: str,
        flock_wait_ms: int,
        traceparent: str | None,
        custody_class: str | None,
        error_code: str | None,
        start_ns: int,
    ) -> Span | None:
        if self.tracer is None:
            return None
        meta: dict[str, Any] = {}
        if traceparent:
            meta["traceparent"] = traceparent
        if custody_class:
            meta["aristoteles.custody.class"] = custody_class
        extra: dict[str, Any] = {
            "aristoteles.oikos.solver_lane": lane.value,
            "aristoteles.oikos.slice": self.config.heavy_slice if lane == Lane.HEAVY else "fast-interactive",
            "aristoteles.oikos.heavy_solver_flock_wait_ms": flock_wait_ms,
        }
        if error_code:
            extra["logos.error.code"] = error_code
        return self.tracer.record_method(
            f"logos/lane/{lane.value}",
            outcome=outcome,
            tool_name=operation,
            meta=meta or None,
            extra_attributes=extra,
            start_ns=start_ns,
        )
