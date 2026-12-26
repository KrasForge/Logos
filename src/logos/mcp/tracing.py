"""MCP W3C traceparent extraction and zero-content span middleware (ADR-0014)."""

from __future__ import annotations

import http.client
import json
import logging
import os
import re
import secrets
import threading
import time
import urllib.parse
from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Protocol

from mcp.shared.exceptions import McpError

from .. import __version__, receipt
from ..contracts import canonical, digest

logger = logging.getLogger("logos.mcp.tracing")

OUTCOME_OK = "ok"
OUTCOME_TOOL_ERROR = "tool_error"
OUTCOME_ABSTAIN = "abstain"
OUTCOME_PROTOCOL_ERROR = "protocol_error"
OUTCOMES = frozenset({OUTCOME_OK, OUTCOME_TOOL_ERROR, OUTCOME_ABSTAIN, OUTCOME_PROTOCOL_ERROR})

PUBLIC_CUSTODY_CLASSES = frozenset({"public_reference", "topical_corpus"})
RESTRICTED_CUSTODY_CLASSES = frozenset({"engagement_airgap", "owner_private", "tlp_restricted"})
CUSTODY_CLASSES = PUBLIC_CUSTODY_CLASSES | RESTRICTED_CUSTODY_CLASSES
DEFAULT_CUSTODY_CLASS = "public_reference"

OTLP_ENDPOINT_ENV = "OTEL_EXPORTER_OTLP_ENDPOINT"
OTLP_TRACES_ENDPOINT_ENV = "OTEL_EXPORTER_OTLP_TRACES_ENDPOINT"
CUSTODY_CLASS_ENV = "LOGOS_CUSTODY_CLASS"
TRACE_FILE_ENV = "LOGOS_TRACE_FILE"

SPAN_KIND_SERVER = 2
OTLP_STATUS_UNSET = 0
OTLP_STATUS_OK = 1
OTLP_STATUS_ERROR = 2

#: Explicit content-bearing keys prohibited by OBS-INV-01.
FORBIDDEN_CONTENT_KEYS = frozenset({
    "gen_ai.prompt",
    "gen_ai.completion",
    "gen_ai.content.prompt",
    "gen_ai.content.completion",
    "mcp.arguments",
    "mcp.result",
    "http.request.body",
    "http.response.body",
    "exception.message",
    "exception.stacktrace",
    "authorization",
})
_FORBIDDEN_KEY_PREFIXES = ("gen_ai.prompt", "gen_ai.completion", "gen_ai.content.")

#: Strict attribute allowlist enforcing OBS-INV-01 (zero plaintext content in spans).
ALLOWED_ATTRIBUTE_KEYS = frozenset({
    "mcp.method",
    "mcp.tool.name",
    "mcp.tool.outcome",
    "aristoteles.custody.class",
    "aristoteles.artifact.sha256",
    "logos.caller.id",
    "logos.request.sha256",
    "logos.request.bytes",
    "logos.response.bytes",
    "logos.response.spilled",
    "logos.verdict.status",
    "logos.verdict.freshness",
    "logos.error.code",
    "logos.error.type",
    "logos.tools.count",
    "http.response.status_code",
    "rpc.jsonrpc.error_code",
})

_DIGEST_KEYS = frozenset({"aristoteles.artifact.sha256", "logos.request.sha256"})
_INT_KEYS = frozenset({
    "logos.request.bytes",
    "logos.response.bytes",
    "logos.tools.count",
    "http.response.status_code",
    "rpc.jsonrpc.error_code",
})
_BOOL_KEYS = frozenset({"logos.response.spilled"})
_EXTRA_ALLOWED_KEYS: set[str] = set()
_EXTRA_INT_KEYS: set[str] = set()


def register_allowed_attribute(key: str, *, kind: str = "str") -> None:
    """Register a zero-content metric/label attribute key into the span allowlist."""
    lowered = key.lower()
    if lowered in FORBIDDEN_CONTENT_KEYS or lowered.startswith(_FORBIDDEN_KEY_PREFIXES):
        raise ValueError(f"cannot allowlist forbidden content key: {key!r}")
    _EXTRA_ALLOWED_KEYS.add(key)
    if kind == "int":
        _EXTRA_INT_KEYS.add(key)

_TRACEPARENT_RE = re.compile(r"^([0-9a-f]{2})-([0-9a-f]{32})-([0-9a-f]{16})-([0-9a-f]{2})(?:-([0-9a-f-]+))?$")
_SHA256_RE = re.compile(r"^sha256:[0-9a-f]{64}$")
_SAFE_METHOD_RE = re.compile(r"^[a-z0-9_./-]{1,64}$")
_SAFE_TOOL_RE = re.compile(r"^[a-z0-9_]+(?:/[a-z0-9_]+)?$")
_SAFE_IDENT_RE = re.compile(r"^[A-Za-z0-9_.:/@-]{1,100}$")


def _new_hex_id(nbytes: int) -> str:
    zero = "0" * (nbytes * 2)
    while (candidate := secrets.token_hex(nbytes)) == zero:
        pass
    return candidate


def _meta_mapping(meta: Any) -> dict[str, Any]:
    if meta is None:
        return {}
    if isinstance(meta, Mapping):
        return dict(meta)
    model_dump = getattr(meta, "model_dump", None)
    if callable(model_dump):
        dumped = model_dump(exclude_none=True)
        if isinstance(dumped, Mapping):
            return dict(dumped)
    raw = getattr(meta, "__dict__", None)
    if isinstance(raw, dict):
        return {k: v for k, v in raw.items() if v is not None}
    return {}


def _headers_mapping(headers: Any) -> dict[str, str]:
    if headers is None:
        return {}
    out: dict[str, str] = {}
    if isinstance(headers, Mapping):
        for key, value in headers.items():
            k = key.decode("latin-1") if isinstance(key, bytes) else str(key)
            v = value.decode("latin-1") if isinstance(value, bytes) else str(value)
            out[k.lower()] = v
        return out
    if isinstance(headers, Iterable):
        for entry in headers:
            if isinstance(entry, tuple) and len(entry) == 2:
                key, value = entry
                k = key.decode("latin-1") if isinstance(key, bytes) else str(key)
                v = value.decode("latin-1") if isinstance(value, bytes) else str(value)
                out[k.lower()] = v
    return out


def _lookup_ci(mapping: Mapping[str, Any], *keys: str) -> Any:
    lowered = {str(k).lower(): v for k, v in mapping.items()}
    for key in keys:
        if (value := lowered.get(key.lower())) is not None:
            return value
    return None


def _clean_tracestate(value: Any) -> str | None:
    if not isinstance(value, str):
        return None
    cleaned = value.strip()
    if not cleaned or len(cleaned) > 512 or any(ord(ch) < 0x20 or ord(ch) == 0x7F for ch in cleaned):
        return None
    return cleaned


@dataclass(frozen=True)
class TraceContext:
    """Extracted or generated W3C trace context."""

    trace_id: str
    span_id: str | None = None
    trace_flags: str = "01"
    tracestate: str | None = None
    version: str = "00"
    remote: bool = False
    source: str = "generated"

    @property
    def sampled(self) -> bool:
        return bool(int(self.trace_flags, 16) & 1)

    @property
    def traceparent(self) -> str | None:
        if self.span_id is None:
            return None
        return f"00-{self.trace_id}-{self.span_id}-{self.trace_flags}"


def parse_traceparent(value: str | None) -> TraceContext | None:
    """Parse a W3C traceparent string, returning None if malformed."""
    if not isinstance(value, str):
        return None
    match = _TRACEPARENT_RE.fullmatch(value.strip().lower())
    if match is None:
        return None
    version, trace_id, span_id, flags, extra = match.groups()
    if version == "ff" or (version == "00" and extra is not None):
        return None
    if trace_id == "0" * 32 or span_id == "0" * 16:
        return None
    return TraceContext(trace_id=trace_id, span_id=span_id, trace_flags=flags, version=version, remote=True)


def extract_trace_context(
    *,
    meta: Any = None,
    params: Mapping[str, Any] | None = None,
    headers: Any = None,
) -> TraceContext:
    """Extract W3C trace context from MCP ``params._meta``, falling back to HTTP headers."""
    meta_map = _meta_mapping(meta)
    if not meta_map and isinstance(params, Mapping):
        meta_map = _meta_mapping(params.get("_meta"))

    raw_meta_tp = _lookup_ci(meta_map, "traceparent")
    if (parsed := parse_traceparent(raw_meta_tp if isinstance(raw_meta_tp, str) else None)) is not None:
        tracestate = _clean_tracestate(_lookup_ci(meta_map, "tracestate"))
        return TraceContext(
            trace_id=parsed.trace_id,
            span_id=parsed.span_id,
            trace_flags=parsed.trace_flags,
            tracestate=tracestate,
            version=parsed.version,
            remote=True,
            source="meta",
        )

    header_map = _headers_mapping(headers)
    raw_header_tp = header_map.get("traceparent")
    if (parsed := parse_traceparent(raw_header_tp)) is not None:
        tracestate = _clean_tracestate(header_map.get("tracestate"))
        return TraceContext(
            trace_id=parsed.trace_id,
            span_id=parsed.span_id,
            trace_flags=parsed.trace_flags,
            tracestate=tracestate,
            version=parsed.version,
            remote=True,
            source="header",
        )

    return TraceContext(trace_id=_new_hex_id(16), span_id=None, trace_flags="01", remote=False, source="generated")


def _normalize_custody(value: Any) -> str | None:
    if not isinstance(value, str):
        return None
    cleaned = value.strip().lower()
    if not cleaned:
        return None
    # Fail-closed: unknown custody labels map to tlp_restricted and never echo arbitrary input.
    return cleaned if cleaned in CUSTODY_CLASSES else "tlp_restricted"


def can_export_remotely(custody_class: str | None) -> bool:
    """OBS-INV-02: only public_reference and topical_corpus may leave the local boundary."""
    return custody_class in PUBLIC_CUSTODY_CLASSES


def resolve_custody_class(
    *,
    meta: Any = None,
    params: Mapping[str, Any] | None = None,
    headers: Any = None,
    default: str | None = None,
) -> str:
    """Resolve the effective custody class, preventing callers from downgrading a restricted server."""
    env_or_default = _normalize_custody(default if default is not None else os.environ.get(CUSTODY_CLASS_ENV))
    if env_or_default is not None and not can_export_remotely(env_or_default):
        return env_or_default

    meta_map = _meta_mapping(meta)
    if not meta_map and isinstance(params, Mapping):
        meta_map = _meta_mapping(params.get("_meta"))
    if (from_meta := _normalize_custody(_lookup_ci(meta_map, "aristoteles.custody.class", "custody_class"))) is not None:
        return from_meta

    header_map = _headers_mapping(headers)
    raw_header = header_map.get("x-aristoteles-custody-class") or header_map.get("x-custody-class")
    if (from_header := _normalize_custody(raw_header)) is not None:
        return from_header

    return env_or_default or DEFAULT_CUSTODY_CLASS


def _safe_tool_name(tool_name: str, known_tools: Mapping[str, Any] | None = None) -> str:
    if known_tools is not None:
        if tool_name in known_tools:
            return tool_name
        short = tool_name.removeprefix("logos/")
        if short in known_tools:
            return tool_name
        return "unknown"
    if len(tool_name) <= 100 and _SAFE_TOOL_RE.fullmatch(tool_name):
        return tool_name
    return "unknown"


def format_span_name(
    method: str,
    tool_name: str | None = None,
    *,
    namespace: str = "logos",
    known_tools: Mapping[str, Any] | None = None,
) -> str:
    """Format a span name as ``<mcp.method> <tool_name>`` (e.g. ``tools/call logos/check_datalog``)."""
    safe_method = method if _SAFE_METHOD_RE.fullmatch(method) else "mcp/unknown"
    if not tool_name:
        return safe_method
    safe_tool = _safe_tool_name(tool_name, known_tools=known_tools)
    qualified = safe_tool if "/" in safe_tool else f"{namespace}/{safe_tool}" if namespace else safe_tool
    return f"{safe_method} {qualified}"


def safe_digest_and_size(value: Any) -> tuple[str, int]:
    """Return ``(sha256:..., byte_length)`` for any JSON-like value without retaining plaintext."""
    try:
        raw = canonical(value)
    except (TypeError, ValueError):
        raw = json.dumps(value, sort_keys=True, separators=(",", ":"), default=str).encode("utf-8")
    return digest(raw), len(raw)


def sanitize_attributes(attributes: Mapping[str, Any]) -> dict[str, str | int | bool | float]:
    """Enforce OBS-INV-01: keep only allowlisted metadata, digests, counts, and bounded enums."""
    clean: dict[str, str | int | bool | float] = {}
    for key, value in attributes.items():
        lowered = key.lower()
        if lowered in FORBIDDEN_CONTENT_KEYS or lowered.startswith(_FORBIDDEN_KEY_PREFIXES):
            continue
        if (key not in ALLOWED_ATTRIBUTE_KEYS and key not in _EXTRA_ALLOWED_KEYS) or value is None:
            continue
        if key in _DIGEST_KEYS:
            if isinstance(value, str) and _SHA256_RE.fullmatch(value):
                clean[key] = value
            continue
        if key in _BOOL_KEYS:
            if isinstance(value, bool):
                clean[key] = value
            continue
        if key in _INT_KEYS or key in _EXTRA_INT_KEYS:
            if isinstance(value, int) and not isinstance(value, bool):
                clean[key] = value
            continue
        if key == "mcp.tool.outcome":
            if isinstance(value, str) and value in OUTCOMES:
                clean[key] = value
            continue
        if key == "aristoteles.custody.class":
            clean[key] = _normalize_custody(value) or "tlp_restricted"
            continue
        if isinstance(value, str) and _SAFE_IDENT_RE.fullmatch(value):
            clean[key] = value
    return clean


def classify_outcome(
    result: Any = None,
    *,
    error: BaseException | None = None,
    http_status: int | None = None,
    jsonrpc_error_code: int | None = None,
) -> str:
    """Classify an MCP call into ``ok | tool_error | abstain | protocol_error``."""
    if http_status is not None and http_status >= 400:
        return OUTCOME_PROTOCOL_ERROR
    if jsonrpc_error_code is not None:
        return OUTCOME_PROTOCOL_ERROR
    if error is not None:
        if isinstance(error, (TimeoutError, ConnectionError, json.JSONDecodeError, McpError)):
            return OUTCOME_PROTOCOL_ERROR
        return OUTCOME_TOOL_ERROR

    if hasattr(result, "isError"):
        if bool(result.isError):
            return OUTCOME_TOOL_ERROR
        structured = getattr(result, "structuredContent", None)
        if isinstance(structured, Mapping) and structured.get("status") == receipt.UNKNOWN:
            return OUTCOME_ABSTAIN
        return OUTCOME_OK

    if isinstance(result, Mapping):
        if result.get("isError") is True:
            return OUTCOME_TOOL_ERROR
        if "jsonrpc" in result and isinstance(result.get("error"), Mapping) and "code" in result["error"]:
            return OUTCOME_PROTOCOL_ERROR
        if result.get("status") == receipt.UNKNOWN:
            return OUTCOME_ABSTAIN
        structured = result.get("structuredContent")
        if isinstance(structured, Mapping) and structured.get("status") == receipt.UNKNOWN:
            return OUTCOME_ABSTAIN
    return OUTCOME_OK


def _otlp_attr_value(value: str | int | bool | float) -> dict[str, Any]:
    if isinstance(value, bool):
        return {"boolValue": value}
    if isinstance(value, int):
        return {"intValue": str(value)}
    if isinstance(value, float):
        return {"doubleValue": value}
    return {"stringValue": value}


@dataclass(frozen=True)
class Span:
    """An immutable, zero-content span conforming to ADR-0014."""

    name: str
    trace_id: str
    span_id: str
    parent_span_id: str | None
    trace_flags: str
    tracestate: str | None
    start_time_unix_nano: int
    end_time_unix_nano: int
    status: str
    attributes: dict[str, str | int | bool | float] = field(default_factory=dict)
    kind: str = "SERVER"

    def __post_init__(self) -> None:
        object.__setattr__(self, "attributes", sanitize_attributes(self.attributes))

    @property
    def custody_class(self) -> str:
        raw = self.attributes.get("aristoteles.custody.class")
        return raw if isinstance(raw, str) else "tlp_restricted"

    @property
    def outcome(self) -> str:
        raw = self.attributes.get("mcp.tool.outcome")
        return raw if isinstance(raw, str) else OUTCOME_OK

    @property
    def traceparent(self) -> str:
        return f"00-{self.trace_id}-{self.span_id}-{self.trace_flags}"

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "trace_id": self.trace_id,
            "span_id": self.span_id,
            "parent_span_id": self.parent_span_id,
            "trace_flags": self.trace_flags,
            "tracestate": self.tracestate,
            "kind": self.kind,
            "start_time_unix_nano": self.start_time_unix_nano,
            "end_time_unix_nano": self.end_time_unix_nano,
            "status": self.status,
            "attributes": dict(self.attributes),
        }

    def to_otlp_span(self) -> dict[str, Any]:
        code = OTLP_STATUS_ERROR if self.status == "ERROR" else OTLP_STATUS_OK if self.status == "OK" else OTLP_STATUS_UNSET
        body: dict[str, Any] = {
            "traceId": self.trace_id,
            "spanId": self.span_id,
            "name": self.name,
            "kind": SPAN_KIND_SERVER,
            "startTimeUnixNano": str(self.start_time_unix_nano),
            "endTimeUnixNano": str(self.end_time_unix_nano),
            "attributes": [{"key": k, "value": _otlp_attr_value(v)} for k, v in sorted(self.attributes.items())],
            "status": {"code": code},
        }
        if self.parent_span_id is not None:
            body["parentSpanId"] = self.parent_span_id
        if self.tracestate is not None:
            body["traceState"] = self.tracestate
        return body

    def to_otlp_payload(self, *, service_name: str = "logos-mcp", service_version: str = __version__) -> dict[str, Any]:
        return {
            "resourceSpans": [{
                "resource": {
                    "attributes": [
                        {"key": "service.name", "value": {"stringValue": service_name}},
                        {"key": "service.version", "value": {"stringValue": service_version}},
                    ],
                },
                "scopeSpans": [{
                    "scope": {"name": "logos.mcp.tracing", "version": service_version},
                    "spans": [self.to_otlp_span()],
                }],
            }],
        }


class SpanExporter(Protocol):
    def export(self, span: Span) -> bool: ...


class InMemorySpanExporter:
    """Thread-safe in-memory span recorder for tests and embedded runners."""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self.spans: list[Span] = []

    def export(self, span: Span) -> bool:
        with self._lock:
            self.spans.append(span)
        return True

    def clear(self) -> None:
        with self._lock:
            self.spans.clear()


class LocalJsonlSpanExporter:
    """Local 0600 JSONL span sink permitted for all custody classes."""

    def __init__(self, path: Path) -> None:
        self.path = path
        self._lock = threading.Lock()

    def export(self, span: Span) -> bool:
        line = (json.dumps(span.to_dict(), sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")
        with self._lock:
            self.path.parent.mkdir(parents=True, exist_ok=True)
            fd = os.open(self.path, os.O_WRONLY | os.O_CREAT | os.O_APPEND, 0o600)
            try:
                os.fchmod(fd, 0o600)
                os.write(fd, line)
            finally:
                os.close(fd)
        return True


Sender = Callable[[str, bytes, dict[str, str]], None]


def _default_otlp_post(timeout: float) -> Sender:
    def post(url: str, payload: bytes, headers: dict[str, str]) -> None:
        parsed = urllib.parse.urlsplit(url)
        if parsed.scheme not in ("http", "https") or not parsed.hostname:
            raise ValueError(f"unsupported OTLP endpoint scheme: {parsed.scheme!r}")
        path = parsed.path or "/v1/traces"
        if parsed.query:
            path = f"{path}?{parsed.query}"
        conn_cls = http.client.HTTPSConnection if parsed.scheme == "https" else http.client.HTTPConnection
        conn = conn_cls(parsed.hostname, parsed.port, timeout=timeout)
        try:
            conn.request("POST", path, body=payload, headers=headers)
            response = conn.getresponse()
            response.read()
            if response.status >= 400:
                raise OSError(f"OTLP collector returned HTTP {response.status}")
        finally:
            conn.close()

    return post


def _normalize_otlp_url(endpoint: str) -> str:
    stripped = endpoint.strip().rstrip("/")
    if not stripped:
        raise ValueError("OTLP endpoint cannot be empty")
    parsed = urllib.parse.urlsplit(stripped)
    if parsed.scheme not in ("http", "https") or not parsed.hostname:
        raise ValueError(f"unsupported OTLP endpoint: {endpoint!r}")
    if parsed.path.rstrip("/").endswith("/v1/traces"):
        return stripped
    return f"{stripped}/v1/traces"


class OTLPHttpSpanExporter:
    """OTLP/HTTP JSON exporter enforcing OBS-INV-02 custody gating."""

    def __init__(
        self,
        endpoint: str,
        *,
        service_name: str = "logos-mcp",
        timeout: float = 2.0,
        sender: Sender | None = None,
    ) -> None:
        self.url = _normalize_otlp_url(endpoint)
        self.service_name = service_name
        self._sender = sender if sender is not None else _default_otlp_post(timeout)
        self._lock = threading.Lock()
        self.exported_count = 0
        self.dropped_restricted_count = 0

    def export(self, span: Span) -> bool:
        if not can_export_remotely(span.custody_class):
            with self._lock:
                self.dropped_restricted_count += 1
            return False
        payload = json.dumps(
            span.to_otlp_payload(service_name=self.service_name),
            sort_keys=True,
            separators=(",", ":"),
        ).encode("utf-8")
        headers = {"Content-Type": "application/json"}
        try:
            self._sender(self.url, payload, headers)
        except Exception as error:
            logger.warning("OTLP span export failed (%s)", type(error).__name__)
            return False
        with self._lock:
            self.exported_count += 1
        return True


class Tracer:
    """MCP span emitter with W3C traceparent chaining, OBS-INV-01, and OBS-INV-02."""

    def __init__(
        self,
        *,
        service_name: str = "logos-mcp",
        local_exporters: Iterable[SpanExporter] = (),
        remote_exporter: OTLPHttpSpanExporter | None = None,
        default_custody_class: str | None = None,
    ) -> None:
        self.service_name = service_name
        self.local_exporters: list[SpanExporter] = list(local_exporters)
        self.remote_exporter = remote_exporter
        self.default_custody_class = default_custody_class
        self._lock = threading.Lock()
        self.blocked_remote_exports = 0

    @classmethod
    def from_env(
        cls,
        *,
        local_exporters: Iterable[SpanExporter] = (),
        sender: Sender | None = None,
    ) -> Tracer:
        locals_list: list[SpanExporter] = list(local_exporters)
        if trace_file := os.environ.get(TRACE_FILE_ENV):
            locals_list.append(LocalJsonlSpanExporter(Path(trace_file)))
        endpoint = os.environ.get(OTLP_TRACES_ENDPOINT_ENV) or os.environ.get(OTLP_ENDPOINT_ENV)
        remote: OTLPHttpSpanExporter | None = None
        if endpoint:
            try:
                remote = OTLPHttpSpanExporter(endpoint, sender=sender)
            except ValueError:
                logger.warning("ignoring invalid OTLP endpoint configuration")
        return cls(
            local_exporters=locals_list,
            remote_exporter=remote,
            default_custody_class=os.environ.get(CUSTODY_CLASS_ENV),
        )

    def emit(self, span: Span) -> Span:
        for exporter in self.local_exporters:
            try:
                exporter.export(span)
            except Exception as error:
                logger.warning("local span export failed (%s)", type(error).__name__)
        if self.remote_exporter is not None:
            if can_export_remotely(span.custody_class):
                self.remote_exporter.export(span)
            else:
                with self._lock:
                    self.blocked_remote_exports += 1
        return span

    def _build_span(
        self,
        *,
        name: str,
        parent: TraceContext,
        outcome: str,
        attributes: Mapping[str, Any],
        start_ns: int | None,
    ) -> Span:
        now = time.time_ns()
        started = start_ns if start_ns is not None else now
        status = "ERROR" if outcome in (OUTCOME_TOOL_ERROR, OUTCOME_PROTOCOL_ERROR) else "OK"
        return Span(
            name=name,
            trace_id=parent.trace_id,
            span_id=_new_hex_id(8),
            parent_span_id=parent.span_id,
            trace_flags=parent.trace_flags,
            tracestate=parent.tracestate,
            start_time_unix_nano=started,
            end_time_unix_nano=max(now, started),
            status=status,
            attributes=dict(attributes),
        )

    def record_tool_call(
        self,
        tool_name: str,
        arguments: Any,
        *,
        caller_id: str | None = None,
        meta: Any = None,
        params: Mapping[str, Any] | None = None,
        headers: Any = None,
        result: Any = None,
        error: BaseException | None = None,
        known_tools: Mapping[str, Any] | None = None,
        method: str = "tools/call",
        start_ns: int | None = None,
    ) -> Span:
        parent = extract_trace_context(meta=meta, params=params, headers=headers)
        custody = resolve_custody_class(
            meta=meta,
            params=params,
            headers=headers,
            default=self.default_custody_class,
        )
        outcome = classify_outcome(result, error=error)
        req_digest, req_bytes = safe_digest_and_size(arguments)
        safe_tool = _safe_tool_name(tool_name, known_tools=known_tools)

        attrs: dict[str, Any] = {
            "mcp.method": method,
            "mcp.tool.name": safe_tool,
            "mcp.tool.outcome": outcome,
            "aristoteles.custody.class": custody,
            "logos.request.sha256": req_digest,
            "logos.request.bytes": req_bytes,
        }
        if caller_id:
            attrs["logos.caller.id"] = caller_id
        if error is not None:
            attrs["logos.error.type"] = type(error).__name__
        elif isinstance(result, Mapping):
            resp_digest, resp_bytes = safe_digest_and_size(result)
            artifact_digest = result.get("spilled") or result.get("receipt_id") or resp_digest
            attrs["aristoteles.artifact.sha256"] = artifact_digest
            raw_bytes = result.get("bytes")
            attrs["logos.response.bytes"] = raw_bytes if isinstance(raw_bytes, int) and not isinstance(raw_bytes, bool) else resp_bytes
            if "spilled" in result:
                attrs["logos.response.spilled"] = True
            if isinstance(result.get("status"), str):
                attrs["logos.verdict.status"] = result["status"]
            if isinstance(result.get("freshness"), str):
                attrs["logos.verdict.freshness"] = result["freshness"]
            err = result.get("error")
            if isinstance(err, Mapping) and isinstance(err.get("code"), str):
                attrs["logos.error.code"] = err["code"]

        span = self._build_span(
            name=format_span_name(method, tool_name, known_tools=known_tools),
            parent=parent,
            outcome=outcome,
            attributes=attrs,
            start_ns=start_ns,
        )
        return self.emit(span)

    def record_method(
        self,
        method: str,
        *,
        outcome: str = OUTCOME_OK,
        tool_name: str | None = None,
        caller_id: str | None = None,
        meta: Any = None,
        params: Mapping[str, Any] | None = None,
        headers: Any = None,
        extra_attributes: Mapping[str, Any] | None = None,
        known_tools: Mapping[str, Any] | None = None,
        start_ns: int | None = None,
    ) -> Span:
        parent = extract_trace_context(meta=meta, params=params, headers=headers)
        custody = resolve_custody_class(
            meta=meta,
            params=params,
            headers=headers,
            default=self.default_custody_class,
        )
        attrs: dict[str, Any] = {
            "mcp.method": method,
            "mcp.tool.outcome": outcome,
            "aristoteles.custody.class": custody,
        }
        if tool_name:
            attrs["mcp.tool.name"] = _safe_tool_name(tool_name, known_tools=known_tools)
        if caller_id:
            attrs["logos.caller.id"] = caller_id
        if extra_attributes:
            attrs.update(extra_attributes)
        span = self._build_span(
            name=format_span_name(method, tool_name, known_tools=known_tools),
            parent=parent,
            outcome=outcome,
            attributes=attrs,
            start_ns=start_ns,
        )
        return self.emit(span)

    def record_protocol_error(
        self,
        *,
        method: str = "mcp/http",
        tool_name: str | None = None,
        caller_id: str | None = None,
        meta: Any = None,
        params: Mapping[str, Any] | None = None,
        headers: Any = None,
        http_status: int | None = None,
        jsonrpc_error_code: int | None = None,
        error: BaseException | None = None,
        known_tools: Mapping[str, Any] | None = None,
        start_ns: int | None = None,
    ) -> Span:
        extra: dict[str, Any] = {}
        if http_status is not None:
            extra["http.response.status_code"] = http_status
        if jsonrpc_error_code is not None:
            extra["rpc.jsonrpc.error_code"] = jsonrpc_error_code
        if error is not None:
            extra["logos.error.type"] = type(error).__name__
        return self.record_method(
            method,
            outcome=OUTCOME_PROTOCOL_ERROR,
            tool_name=tool_name,
            caller_id=caller_id,
            meta=meta,
            params=params,
            headers=headers,
            extra_attributes=extra,
            known_tools=known_tools,
            start_ns=start_ns,
        )
