import asyncio
import http.server
import json
import os
import stat
import sys
import threading

import httpx
import pytest
from conftest import ROOT, fixture
from mcp import ClientSession, StdioServerParameters, types
from mcp.client.stdio import stdio_client
from mcp.shared.exceptions import McpError

from logos.catalog import Catalog
from logos.mcp import server
from logos.mcp.access import CHECK, LOCAL, PROVE, Tokens
from logos.mcp.tools import TOOLS, Service
from logos.mcp.tracing import (
    CUSTODY_CLASS_ENV,
    OTLP_ENDPOINT_ENV,
    OUTCOME_ABSTAIN,
    OUTCOME_OK,
    OUTCOME_PROTOCOL_ERROR,
    OUTCOME_TOOL_ERROR,
    PUBLIC_CUSTODY_CLASSES,
    RESTRICTED_CUSTODY_CLASSES,
    TRACE_FILE_ENV,
    InMemorySpanExporter,
    LocalJsonlSpanExporter,
    OTLPHttpSpanExporter,
    Span,
    Tracer,
    can_export_remotely,
    classify_outcome,
    extract_trace_context,
    format_span_name,
    parse_traceparent,
    resolve_custody_class,
    sanitize_attributes,
)

TOKEN_ALL = "c" * 40
TOKEN_CHECK = "d" * 40
PARENT_TRACE_ID = "4bf92f3577b34da6a3ce929d0e0e4736"
PARENT_SPAN_ID = "00f067aa0ba902b7"
PARENT_TP = f"00-{PARENT_TRACE_ID}-{PARENT_SPAN_ID}-01"
ALT_TRACE_ID = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
ALT_SPAN_ID = "bbbbbbbbbbbbbbbb"
ALT_TP = f"00-{ALT_TRACE_ID}-{ALT_SPAN_ID}-01"


@pytest.fixture
def service(tmp_path):
    return Service(Catalog(), tmp_path / "spill")


@pytest.fixture
def token_file(tmp_path):
    path = tmp_path / "tokens.json"
    path.write_text(json.dumps({
        TOKEN_ALL: {"client_id": "caller-full", "scopes": [CHECK, PROVE]},
        TOKEN_CHECK: {"client_id": "caller-check", "scopes": [CHECK]},
    }))
    path.chmod(0o600)
    return path


def _http_headers(token=TOKEN_ALL, **extra):
    return {"Authorization": f"Bearer {token}", "Accept": "application/json, text/event-stream", **extra}


def test_parse_and_extract_traceparent_priority():
    parsed = parse_traceparent(PARENT_TP.upper())
    assert parsed is not None
    assert (parsed.trace_id, parsed.span_id, parsed.trace_flags) == (PARENT_TRACE_ID, PARENT_SPAN_ID, "01")

    for malformed in (
        None,
        "",
        "not-a-traceparent",
        f"ff-{PARENT_TRACE_ID}-{PARENT_SPAN_ID}-01",
        f"00-{'0' * 32}-{PARENT_SPAN_ID}-01",
        f"00-{PARENT_TRACE_ID}-{'0' * 16}-01",
        f"{PARENT_TP}-extra",
        f"00-{PARENT_TRACE_ID[:30]}-{PARENT_SPAN_ID}-01",
    ):
        assert parse_traceparent(malformed) is None

    # Future version with trailing segment is accepted per W3C Trace Context.
    future = parse_traceparent(f"01-{PARENT_TRACE_ID}-{PARENT_SPAN_ID}-01-abcd")
    assert future is not None and future.trace_id == PARENT_TRACE_ID

    # params._meta wins over HTTP header fallback.
    ctx_meta = extract_trace_context(
        params={"_meta": {"traceparent": PARENT_TP, "tracestate": "vendor=1"}},
        headers={"Traceparent": ALT_TP, "Tracestate": "other=2"},
    )
    assert (ctx_meta.trace_id, ctx_meta.span_id, ctx_meta.tracestate, ctx_meta.source) == (
        PARENT_TRACE_ID, PARENT_SPAN_ID, "vendor=1", "meta",
    )

    # HTTP header fallback when _meta is absent or malformed.
    ctx_header = extract_trace_context(
        params={"_meta": {"traceparent": "invalid"}},
        headers=[(b"traceparent", ALT_TP.encode()), (b"tracestate", b"edge=ok")],
    )
    assert (ctx_header.trace_id, ctx_header.span_id, ctx_header.tracestate, ctx_header.source) == (
        ALT_TRACE_ID, ALT_SPAN_ID, "edge=ok", "header",
    )

    # Fresh root trace generated when neither is present.
    ctx_gen = extract_trace_context()
    assert len(ctx_gen.trace_id) == 32 and ctx_gen.trace_id != "0" * 32
    assert ctx_gen.span_id is None and ctx_gen.remote is False and ctx_gen.source == "generated"


def test_format_span_name_convention():
    assert format_span_name("tools/call", "logos/check_datalog") == "tools/call logos/check_datalog"
    assert format_span_name("tools/call", "verify_datalog_equivalence") == "tools/call logos/verify_datalog_equivalence"
    assert format_span_name("tools/list") == "tools/list"
    assert format_span_name("tools/call", "SECRET VALUE WITH SPACES") == "tools/call logos/unknown"


def test_classify_outcome_all_four_states():
    assert classify_outcome({"status": "VERIFIED_BOUNDED"}) == OUTCOME_OK
    assert classify_outcome({"status": "PROVEN_UNBOUNDED"}) == OUTCOME_OK
    assert classify_outcome({"status": "REFUTED"}) == OUTCOME_OK
    assert classify_outcome({"freshness": "UNCHECKED"}) == OUTCOME_OK

    assert classify_outcome({"status": "UNKNOWN_OR_TIMEOUT"}) == OUTCOME_ABSTAIN
    assert classify_outcome({"structuredContent": {"status": "UNKNOWN_OR_TIMEOUT"}, "isError": False}) == OUTCOME_ABSTAIN
    assert classify_outcome(types.CallToolResult(content=[], structuredContent={"status": "UNKNOWN_OR_TIMEOUT"}, isError=False)) == OUTCOME_ABSTAIN

    assert classify_outcome({"isError": True}) == OUTCOME_TOOL_ERROR
    assert classify_outcome(types.CallToolResult(content=[], isError=True)) == OUTCOME_TOOL_ERROR
    assert classify_outcome(error=server.ToolError("bad args")) == OUTCOME_TOOL_ERROR

    assert classify_outcome(http_status=401) == OUTCOME_PROTOCOL_ERROR
    assert classify_outcome(http_status=405) == OUTCOME_PROTOCOL_ERROR
    assert classify_outcome(jsonrpc_error_code=-32602) == OUTCOME_PROTOCOL_ERROR
    assert classify_outcome({"jsonrpc": "2.0", "id": 1, "error": {"code": -32601, "message": "not found"}}) == OUTCOME_PROTOCOL_ERROR
    assert classify_outcome(error=TimeoutError("deadline")) == OUTCOME_PROTOCOL_ERROR
    assert classify_outcome(error=McpError(types.ErrorData(code=-32602, message="invalid"))) == OUTCOME_PROTOCOL_ERROR


def test_http_traceparent_chaining_and_outcomes(service, token_file):
    recorder = InMemorySpanExporter()
    tracer = Tracer(local_exporters=[recorder])
    app = server.application(service, Tokens(token_file), tracer=tracer)

    async def go():
        async with app.router.lifespan_context(app), httpx.AsyncClient(
            transport=httpx.ASGITransport(app), base_url="http://127.0.0.1:8300"
        ) as client:
            # 1. ok verdict with JSON-RPC params._meta.traceparent + tracestate
            resp_ok = await client.post("/mcp", headers=_http_headers(), json={
                "jsonrpc": "2.0",
                "id": 1,
                "method": "tools/call",
                "params": {
                    "name": "verify_datalog_equivalence",
                    "arguments": {"check": fixture("datalog_reachability.json")},
                    "_meta": {"traceparent": PARENT_TP, "tracestate": "k=v"},
                },
            })
            assert resp_ok.status_code == 200
            assert resp_ok.json()["result"]["structuredContent"]["status"] == "VERIFIED_BOUNDED"

            # 2. abstain verdict (UNKNOWN_OR_TIMEOUT) with HTTP traceparent header fallback
            resp_abstain = await client.post(
                "/mcp",
                headers=_http_headers(traceparent=ALT_TP, tracestate="hdr=1"),
                json={
                    "jsonrpc": "2.0",
                    "id": 2,
                    "method": "tools/call",
                    "params": {
                        "name": "run_model_check",
                        "arguments": {"model": {"contract": "invalid"}},
                    },
                },
            )
            assert resp_abstain.status_code == 200
            assert resp_abstain.json()["result"]["structuredContent"]["status"] == "UNKNOWN_OR_TIMEOUT"

            # 3. tool_error (isError: true via missing scope)
            resp_tool_err = await client.post(
                "/mcp",
                headers=_http_headers(token=TOKEN_CHECK),
                json={
                    "jsonrpc": "2.0",
                    "id": 3,
                    "method": "tools/call",
                    "params": {
                        "name": "run_z3_check",
                        "arguments": {"smt2": "(declare-const violation Bool)"},
                        "_meta": {"traceparent": PARENT_TP},
                    },
                },
            )
            assert resp_tool_err.status_code == 200
            assert resp_tool_err.json()["result"]["isError"] is True

            # 4. protocol_error: HTTP 401 with HTTP traceparent header
            resp_401 = await client.post(
                "/mcp",
                headers={"Authorization": "Bearer wrong", "traceparent": ALT_TP},
                json={"jsonrpc": "2.0", "id": 4, "method": "tools/list", "params": {}},
            )
            assert resp_401.status_code == 401

            # 5. protocol_error: HTTP 405
            resp_405 = await client.get("/mcp", headers=_http_headers(traceparent=ALT_TP))
            assert resp_405.status_code == 405

            # 6. protocol_error: JSON-RPC schema failure (-32602) carrying params._meta.traceparent
            resp_rpc_err = await client.post(
                "/mcp",
                headers=_http_headers(),
                json={
                    "jsonrpc": "2.0",
                    "id": 6,
                    "method": "tools/call",
                    "params": {"_meta": {"traceparent": PARENT_TP}},
                },
            )
            assert resp_rpc_err.status_code == 200
            assert resp_rpc_err.json()["error"]["code"] == -32602

            # 7. explicit tools/list with JSON-RPC params._meta.traceparent
            resp_list = await client.post(
                "/mcp",
                headers=_http_headers(),
                json={
                    "jsonrpc": "2.0",
                    "id": 7,
                    "method": "tools/list",
                    "params": {"_meta": {"traceparent": PARENT_TP}},
                },
            )
            assert resp_list.status_code == 200
            assert len(resp_list.json()["result"]["tools"]) == len(TOOLS)

    asyncio.run(go())

    assert len(recorder.spans) == 7
    s_ok, s_abstain, s_tool_err, s_401, s_405, s_rpc_err, s_list = recorder.spans

    # Verify parent-child W3C traceparent chaining & naming
    assert s_ok.name == "tools/call logos/verify_datalog_equivalence"
    assert (s_ok.trace_id, s_ok.parent_span_id, s_ok.tracestate) == (PARENT_TRACE_ID, PARENT_SPAN_ID, "k=v")
    assert len(s_ok.span_id) == 16 and s_ok.span_id != PARENT_SPAN_ID
    assert (s_ok.outcome, s_ok.status) == (OUTCOME_OK, "OK")
    assert s_ok.attributes["logos.verdict.status"] == "VERIFIED_BOUNDED"
    assert str(s_ok.attributes["aristoteles.artifact.sha256"]).startswith("sha256:")
    assert str(s_ok.attributes["logos.request.sha256"]).startswith("sha256:")

    # Verify abstain (UNKNOWN_OR_TIMEOUT) + HTTP traceparent header fallback
    assert s_abstain.name == "tools/call logos/run_model_check"
    assert (s_abstain.trace_id, s_abstain.parent_span_id, s_abstain.tracestate) == (ALT_TRACE_ID, ALT_SPAN_ID, "hdr=1")
    assert (s_abstain.outcome, s_abstain.status) == (OUTCOME_ABSTAIN, "OK")
    assert s_abstain.attributes["logos.verdict.status"] == "UNKNOWN_OR_TIMEOUT"

    # Verify tool_error (isError: true)
    assert s_tool_err.name == "tools/call logos/run_z3_check"
    assert (s_tool_err.trace_id, s_tool_err.parent_span_id) == (PARENT_TRACE_ID, PARENT_SPAN_ID)
    assert (s_tool_err.outcome, s_tool_err.status) == (OUTCOME_TOOL_ERROR, "ERROR")
    assert s_tool_err.attributes["logos.error.type"] == "ToolError"

    # Verify protocol_error (401, 405, JSON-RPC -32602)
    assert (s_401.outcome, s_401.status, s_401.attributes["http.response.status_code"]) == (OUTCOME_PROTOCOL_ERROR, "ERROR", 401)
    assert (s_401.trace_id, s_401.parent_span_id) == (ALT_TRACE_ID, ALT_SPAN_ID)

    assert (s_405.outcome, s_405.status, s_405.attributes["http.response.status_code"]) == (OUTCOME_PROTOCOL_ERROR, "ERROR", 405)
    assert (s_405.trace_id, s_405.parent_span_id) == (ALT_TRACE_ID, ALT_SPAN_ID)

    assert (s_rpc_err.outcome, s_rpc_err.status, s_rpc_err.attributes["rpc.jsonrpc.error_code"]) == (OUTCOME_PROTOCOL_ERROR, "ERROR", -32602)
    assert (s_rpc_err.trace_id, s_rpc_err.parent_span_id) == (PARENT_TRACE_ID, PARENT_SPAN_ID)

    # Verify explicit tools/list span (and no spurious tools/list spans during tools/call)
    assert s_list.name == "tools/list"
    assert (s_list.trace_id, s_list.parent_span_id) == (PARENT_TRACE_ID, PARENT_SPAN_ID)
    assert (s_list.outcome, s_list.status, s_list.attributes["logos.tools.count"]) == (OUTCOME_OK, "OK", len(TOOLS))


def test_stdio_traceparent_chaining_writes_local_trace_file(tmp_path):
    trace_file = tmp_path / "stdio_traces.jsonl"
    env = {**os.environ, TRACE_FILE_ENV: str(trace_file)}

    async def go():
        params = StdioServerParameters(command=sys.executable, args=["-m", "logos.cli", "serve"], cwd=str(ROOT), env=env)
        async with stdio_client(params) as (read, write), ClientSession(read, write) as session:
            await session.initialize()
            res = await session.call_tool(
                "run_z3_check",
                {"smt2": "(declare-const violation Bool)(assert (not violation))"},
                meta={"traceparent": PARENT_TP, "tracestate": "stdio=1"},
            )
            assert not res.isError
            assert res.structuredContent["status"] == "PROVEN_UNBOUNDED"

    asyncio.run(go())

    lines = [json.loads(line) for line in trace_file.read_text(encoding="utf-8").splitlines() if line.strip()]
    # ClientSession.call_tool sends tools/call followed by tools/list to validate structuredContent.
    assert [entry["name"] for entry in lines] == ["tools/call logos/run_z3_check", "tools/list"]
    span = lines[0]
    assert (span["trace_id"], span["parent_span_id"], span["tracestate"]) == (PARENT_TRACE_ID, PARENT_SPAN_ID, "stdio=1")
    assert span["attributes"]["mcp.tool.outcome"] == OUTCOME_OK
    assert lines[1]["attributes"]["mcp.tool.outcome"] == OUTCOME_OK
    assert lines[1]["attributes"]["logos.tools.count"] == len(TOOLS)
    assert stat.S_IMODE(trace_file.stat().st_mode) == 0o600


def test_obs_inv_01_zero_plaintext_in_spans(service, tmp_path):
    secret = "CANARY_SECRET_PLAINTEXT_9f8e7d6c5b"
    recorder = InMemorySpanExporter()
    trace_file = tmp_path / "obs_inv_01.jsonl"
    tracer = Tracer(local_exporters=[recorder, LocalJsonlSpanExporter(trace_file)])

    # 1. Valid SMT call embedding secret in SMT-LIB comment
    found = server.run(
        service,
        LOCAL,
        "run_z3_check",
        {"smt2": f"; {secret}\n(declare-const violation Bool)(assert (not violation))"},
        tracer=tracer,
        meta={"traceparent": PARENT_TP},
    )
    assert found["status"] == "PROVEN_UNBOUNDED"

    # 2. Invalid SMT call causing LogosError / UNKNOWN_OR_TIMEOUT with secret in payload
    abstained = server.run(
        service,
        LOCAL,
        "run_z3_check",
        {"smt2": f"(eval {secret})"},
        tracer=tracer,
        meta={"traceparent": PARENT_TP},
    )
    assert abstained["status"] == "UNKNOWN_OR_TIMEOUT"

    # 3. Schema-failing call where ToolError message echoes argument containing secret
    with pytest.raises(server.ToolError):
        server.run(
            service,
            LOCAL,
            "run_z3_check",
            {"smt2": 123, "unexpected": secret},
            tracer=tracer,
            meta={"traceparent": PARENT_TP},
        )

    # 4. Unknown tool whose name itself carries the secret
    with pytest.raises(server.ToolError):
        server.run(
            service,
            LOCAL,
            f"unknown_{secret}",
            {"payload": secret},
            tracer=tracer,
            meta={"traceparent": PARENT_TP},
        )

    # 5. Spilled result read_result returning text containing secret
    spilled_digest = service.keep({"a_secret_body": secret, "padding": "x" * 3000})
    page = server.run(
        service,
        LOCAL,
        "read_result",
        {"digest": spilled_digest},
        tracer=tracer,
        meta={"traceparent": PARENT_TP},
    )
    assert secret in page["text"]

    # 6. Direct attempt to smuggle forbidden content keys into Span / sanitize_attributes
    sanitized = sanitize_attributes({
        "gen_ai.prompt": secret,
        "gen_ai.completion": secret,
        "gen_ai.content.prompt": secret,
        "mcp.arguments": secret,
        "mcp.result": secret,
        "exception.message": secret,
        "authorization": f"Bearer {secret}",
        "mcp.tool.outcome": OUTCOME_OK,
        "aristoteles.custody.class": secret,
    })
    assert sanitized == {"mcp.tool.outcome": OUTCOME_OK, "aristoteles.custody.class": "tlp_restricted"}

    forged = Span(
        name="tools/call logos/run_z3_check",
        trace_id=PARENT_TRACE_ID,
        span_id=ALT_SPAN_ID,
        parent_span_id=PARENT_SPAN_ID,
        trace_flags="01",
        tracestate=None,
        start_time_unix_nano=1,
        end_time_unix_nano=2,
        status="OK",
        attributes={"gen_ai.prompt": secret, "mcp.arguments": secret, "mcp.tool.outcome": OUTCOME_OK},
    )
    assert secret not in json.dumps(forged.to_dict())
    assert secret not in json.dumps(forged.to_otlp_payload())

    # Assert ZERO occurrences of secret across every emitted span, OTLP payload, and local JSONL file.
    assert len(recorder.spans) == 5
    for span in recorder.spans:
        serialized = json.dumps(span.to_dict())
        otlp = json.dumps(span.to_otlp_payload())
        assert secret not in serialized
        assert secret not in otlp
        assert str(span.attributes["logos.request.sha256"]).startswith("sha256:")
        assert isinstance(span.attributes["logos.request.bytes"], int)
    assert secret not in trace_file.read_text(encoding="utf-8")


def test_obs_inv_02_custody_blocks_remote_otlp_forwarding(service, tmp_path, monkeypatch):
    sent: list[tuple[str, dict]] = []

    def spy_sender(url: str, payload: bytes, headers: dict[str, str]) -> None:
        assert headers["Content-Type"] == "application/json"
        sent.append((url, json.loads(payload.decode("utf-8"))))

    trace_file = tmp_path / "custody.jsonl"
    monkeypatch.setenv(OTLP_ENDPOINT_ENV, "http://collector.example:4318")
    monkeypatch.setenv(TRACE_FILE_ENV, str(trace_file))
    monkeypatch.delenv(CUSTODY_CLASS_ENV, raising=False)

    recorder = InMemorySpanExporter()
    tracer = Tracer.from_env(local_exporters=[recorder], sender=spy_sender)
    assert tracer.remote_exporter is not None
    assert tracer.remote_exporter.url == "http://collector.example:4318/v1/traces"

    # Restricted classes MUST NEVER be forwarded remotely, even if OTEL_EXPORTER_OTLP_ENDPOINT is set.
    for restricted in sorted(RESTRICTED_CUSTODY_CLASSES):
        assert not can_export_remotely(restricted)
        span = tracer.record_tool_call(
            "run_z3_check",
            {"smt2": "(declare-const violation Bool)"},
            caller_id="caller",
            meta={"traceparent": PARENT_TP, "aristoteles.custody.class": restricted},
            result={"status": "PROVEN_UNBOUNDED"},
        )
        assert span.custody_class == restricted
        # Defense in depth: even calling OTLPHttpSpanExporter.export directly blocks restricted spans!
        assert tracer.remote_exporter.export(span) is False

    # Unknown/unrecognized custody class fails closed to tlp_restricted and is blocked.
    unknown_span = tracer.record_tool_call(
        "run_z3_check",
        {"smt2": "(declare-const violation Bool)"},
        caller_id="caller",
        meta={"traceparent": PARENT_TP, "aristoteles.custody.class": "unregistered_secret_tier"},
        result={"status": "PROVEN_UNBOUNDED"},
    )
    assert unknown_span.custody_class == "tlp_restricted"
    assert len(sent) == 0
    assert tracer.blocked_remote_exports == 4
    assert tracer.remote_exporter.dropped_restricted_count == 3

    # Public classes ARE forwarded as valid OTLP/HTTP JSON payloads.
    for public in sorted(PUBLIC_CUSTODY_CLASSES):
        assert can_export_remotely(public)
        span = tracer.record_tool_call(
            "verify_datalog_equivalence",
            {"check": {}},
            caller_id="caller",
            headers={"X-Aristoteles-Custody-Class": public, "traceparent": PARENT_TP},
            result={"status": "VERIFIED_BOUNDED"},
        )
        assert span.custody_class == public

    assert len(sent) == 2
    assert tracer.remote_exporter.exported_count == 2
    for url, payload in sent:
        assert url == "http://collector.example:4318/v1/traces"
        otlp_span = payload["resourceSpans"][0]["scopeSpans"][0]["spans"][0]
        assert otlp_span["traceId"] == PARENT_TRACE_ID
        assert otlp_span["parentSpanId"] == PARENT_SPAN_ID
        assert otlp_span["name"] == "tools/call logos/verify_datalog_equivalence"

    # All 6 spans (restricted + public) were written locally to 0600 JSONL file.
    local_lines = [json.loads(line) for line in trace_file.read_text(encoding="utf-8").splitlines() if line.strip()]
    assert len(local_lines) == 6
    assert stat.S_IMODE(trace_file.stat().st_mode) == 0o600


def test_obs_inv_02_server_custody_cannot_be_downgraded(monkeypatch):
    monkeypatch.setenv(CUSTODY_CLASS_ENV, "engagement_airgap")
    resolved = resolve_custody_class(
        meta={"aristoteles.custody.class": "public_reference"},
        headers={"X-Aristoteles-Custody-Class": "public_reference"},
    )
    assert resolved == "engagement_airgap"
    assert not can_export_remotely(resolved)


def test_otlp_http_real_loopback_delivery():
    received: list[tuple[str, dict]] = []

    class Handler(http.server.BaseHTTPRequestHandler):
        def do_POST(self) -> None:
            length = int(self.headers.get("Content-Length", "0"))
            body = json.loads(self.rfile.read(length).decode("utf-8"))
            received.append((self.path, body))
            self.send_response(200)
            self.end_headers()

        def log_message(self, format: str, *args: object) -> None:
            pass

    httpd = http.server.HTTPServer(("127.0.0.1", 0), Handler)
    port = httpd.server_address[1]
    thread = threading.Thread(target=httpd.serve_forever, daemon=True)
    thread.start()
    try:
        exporter = OTLPHttpSpanExporter(f"http://127.0.0.1:{port}")
        tracer = Tracer(remote_exporter=exporter)
        tracer.record_tool_call(
            "run_model_check",
            {"model": {}},
            meta={"traceparent": PARENT_TP, "aristoteles.custody.class": "engagement_airgap"},
            result={"status": "VERIFIED_BOUNDED"},
        )
        tracer.record_tool_call(
            "run_model_check",
            {"model": {}},
            meta={"traceparent": PARENT_TP, "aristoteles.custody.class": "public_reference"},
            result={"status": "VERIFIED_BOUNDED"},
        )
    finally:
        httpd.shutdown()
        httpd.server_close()

    assert len(received) == 1
    path, payload = received[0]
    assert path == "/v1/traces"
    span = payload["resourceSpans"][0]["scopeSpans"][0]["spans"][0]
    assert span["name"] == "tools/call logos/run_model_check"
    assert span["traceId"] == PARENT_TRACE_ID


def test_tracing_module_is_client_agnostic():
    """LOGOS-INV-04: src/logos/mcp/tracing.py must never reference client repositories."""
    source = (ROOT / "src/logos/mcp/tracing.py").read_text(encoding="utf-8").lower()
    forbidden_clients = (
        "noesis",
        "modulo",
        "praxis",
        "techne",
        "chora",
        "metron",
        "oikos",
        "laplace",
        "basanos",
        "morphe",
        "audit_core",
    )
    for name in forbidden_clients:
        assert name not in source, f"client repo name {name!r} leaked into tracing.py"
