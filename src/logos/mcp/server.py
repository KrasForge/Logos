"""The MCP server. Over HTTP each request stands for itself and carries its token; there are no sessions."""

from __future__ import annotations

import argparse
import asyncio
import contextlib
import functools
import json
import logging
import os
import signal
import ssl
import sys
import tempfile
import time
import uuid
from collections.abc import AsyncIterator, Iterator
from pathlib import Path
from typing import Any

import anyio
import jsonschema
import uvicorn
from mcp import types
from mcp.server.lowlevel import Server as Protocol
from mcp.server.stdio import stdio_server
from mcp.server.streamable_http_manager import StreamableHTTPSessionManager
from starlette.applications import Starlette
from starlette.requests import Request
from starlette.responses import JSONResponse, Response
from starlette.routing import Route
from starlette.types import Receive, Scope, Send

from .. import __version__, toolchain
from ..catalog import Catalog
from ..contracts import LogosError
from ..runners import process
from .access import LOCAL, Caller, Tokens
from .tools import TOOLS, Service, call
from .tracing import OUTCOME_OK, Tracer

LARGEST_REQUEST = 2**21
WHO = "logos.caller"
TRACE_STATE = "logos.trace_state"
FOLLOW_SECONDS = 30.0
logger = logging.getLogger("logos.mcp")


class ToolError(Exception):
    """The answer to a call that did not work, fit for the caller."""


def _peek_jsonrpc(raw: bytes | bytearray) -> tuple[dict[str, Any] | None, str | None, str | None]:
    if not raw:
        return None, None, None
    try:
        parsed = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, ValueError):
        return None, None, None
    if not isinstance(parsed, dict):
        return None, None, None
    raw_method = parsed.get("method")
    method = raw_method if isinstance(raw_method, str) else None
    raw_params = parsed.get("params")
    params: dict[str, Any] = raw_params if isinstance(raw_params, dict) else {}
    raw_meta = params.get("_meta")
    meta = raw_meta if isinstance(raw_meta, dict) else None
    raw_name = params.get("name")
    tool_name = raw_name if isinstance(raw_name, str) else None
    return meta, method, tool_name


def _peek_jsonrpc_error_code(raw: bytes | bytearray) -> int | None:
    if not raw:
        return None
    try:
        parsed = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, ValueError):
        return None
    if not isinstance(parsed, dict):
        return None
    err = parsed.get("error")
    if isinstance(err, dict):
        code = err.get("code")
        if isinstance(code, int) and not isinstance(code, bool):
            return code
    return None


def protocol(service: Service, stdio: Caller | None = None, tracer: Tracer | None = None) -> Protocol[Any, Any]:
    server: Protocol[Any, Any] = Protocol("logos-mcp", version=__version__)
    active_tracer = tracer if tracer is not None else Tracer.from_env()

    def caller() -> Caller:
        if stdio:
            return stdio
        found: Caller = server.request_context.request.scope[WHO]  # type: ignore[union-attr]
        return found

    def request_meta_and_headers() -> tuple[Any, Any]:
        try:
            ctx = server.request_context
        except LookupError:
            return None, None
        meta = ctx.meta
        request = ctx.request
        headers: Any = None
        if request is not None:
            scope = getattr(request, "scope", None)
            if isinstance(scope, dict) and TRACE_STATE in scope:
                scope[TRACE_STATE]["handled"] = True
            headers = getattr(request, "headers", None)
            if headers is None and isinstance(scope, dict):
                headers = scope.get("headers")
        return meta, headers

    async def listed(request: types.ListToolsRequest) -> types.ListToolsResult:
        start_ns = time.time_ns()
        who = caller()
        scopes = who.scopes
        found = [types.Tool(name=t.name, description=t.description, inputSchema=t.schema,
                            annotations=types.ToolAnnotations(readOnlyHint=True, openWorldHint=False))
                 for t in TOOLS.values() if t.scope in scopes]
        if request is not None:  # Server._get_cached_tool_definition passes None on internal cache refresh
            meta, headers = request_meta_and_headers()
            active_tracer.record_method(
                "tools/list",
                outcome=OUTCOME_OK,
                caller_id=who.id,
                meta=meta,
                headers=headers,
                extra_attributes={"logos.tools.count": len(found)},
                start_ns=start_ns,
            )
        return types.ListToolsResult(tools=found)

    async def called(name: str, arguments: dict[str, Any]) -> dict[str, Any]:
        who = caller()
        meta, headers = request_meta_and_headers()
        return await anyio.to_thread.run_sync(
            functools.partial(run, service, who, name, arguments, tracer=active_tracer, meta=meta, headers=headers)
        )

    server.list_tools()(listed)  # type: ignore[no-untyped-call]
    server.call_tool(validate_input=False)(called)  # run() checks the arguments, after the scope
    return server


def run(
    service: Service,
    who: Caller,
    name: str,
    arguments: dict[str, Any],
    *,
    tracer: Tracer | None = None,
    meta: Any = None,
    headers: Any = None,
) -> dict[str, Any]:
    start_ns = time.time_ns()
    tool, number = TOOLS.get(name), uuid.uuid4().hex[:12]
    try:
        if tool is None:
            raise ToolError(f"there is no tool {name[:100]!r} here")
        if tool.scope not in who.scopes:
            raise ToolError(f"{name} needs the scope {tool.scope}")
        if wrong := next(jsonschema.Draft202012Validator(tool.schema).iter_errors(arguments), None):
            raise ToolError(f"the arguments are wrong: {'.'.join(map(str, wrong.absolute_path))} {wrong.message[:300]}")
        try:
            found = call(service, tool, arguments)
        except LogosError as error:
            raise ToolError(f"{error.code}: {error}") from None
        except Exception:
            logger.exception("%s failed (%s)", name, number)
            raise ToolError(f"internal error; the log of the server says more under {number}") from None
    except ToolError as error:
        if tracer is not None:
            tracer.record_tool_call(
                name,
                arguments,
                caller_id=who.id,
                meta=meta,
                headers=headers,
                error=error,
                known_tools=TOOLS,
                start_ns=start_ns,
            )
        raise
    if tracer is not None:
        tracer.record_tool_call(
            name,
            arguments,
            caller_id=who.id,
            meta=meta,
            headers=headers,
            result=found,
            known_tools=TOOLS,
            start_ns=start_ns,
        )
    logger.info("%s %s called %s: %s", number, who.id, name, found.get("status") or found.get("freshness") or "read")
    return found


class Guard:
    """Lets a request through only with a token of the file. It reads no body."""

    def __init__(self, inner: Any, tokens: Tokens, tracer: Tracer | None = None) -> None:
        self.inner, self.tokens, self.tracer = inner, tokens, tracer

    async def __call__(self, scope: Scope, receive: Receive, send: Send) -> None:
        start_ns = time.time_ns()
        headers = scope["headers"]
        given = [value for name, value in headers if name == b"authorization"]
        kind, _, token = (given[0] if len(given) == 1 else b"").decode("latin-1").partition(" ")
        who = self.tokens.caller(token.strip()) if kind.lower() == "bearer" else None
        if who is None:
            if self.tracer is not None:
                self.tracer.record_protocol_error(method="mcp/http", headers=headers, http_status=401, start_ns=start_ns)
            answer = Response(status_code=401, headers={"WWW-Authenticate": "Bearer"})
            await answer(scope, receive, send)
            return
        if scope["method"] != "POST":
            if self.tracer is not None:
                self.tracer.record_protocol_error(
                    method="mcp/http", headers=headers, http_status=405, caller_id=who.id, start_ns=start_ns
                )
            answer = Response(status_code=405, headers={"Allow": "POST"})
            await answer(scope, receive, send)
            return
        if self.tracer is None:
            await self.inner({**scope, WHO: who}, receive, send)
            return
        state: dict[str, Any] = {"handled": False, "status": 200}
        req_buf = bytearray()
        resp_buf = bytearray()

        async def traced_receive() -> Any:
            message = await receive()
            if message.get("type") == "http.request" and len(req_buf) < 65536:
                body = message.get("body", b"")
                if body:
                    req_buf.extend(body[: 65536 - len(req_buf)])
            return message

        async def traced_send(message: Any) -> None:
            if message.get("type") == "http.response.start":
                state["status"] = int(message.get("status", 200))
            elif message.get("type") == "http.response.body" and not state["handled"] and len(resp_buf) < 16384:
                body = message.get("body", b"")
                if body:
                    resp_buf.extend(body[: 16384 - len(resp_buf)])
            await send(message)

        try:
            await self.inner({**scope, WHO: who, TRACE_STATE: state}, traced_receive, traced_send)
        except Exception as error:
            if not state["handled"]:
                meta, method, tool_name = _peek_jsonrpc(req_buf)
                self.tracer.record_protocol_error(
                    method=method or "mcp/http",
                    tool_name=tool_name,
                    caller_id=who.id,
                    meta=meta,
                    headers=headers,
                    http_status=500,
                    error=error,
                    known_tools=TOOLS,
                    start_ns=start_ns,
                )
            raise
        if not state["handled"]:
            status = int(state["status"])
            error_code = _peek_jsonrpc_error_code(resp_buf)
            if status >= 400 or error_code is not None:
                meta, method, tool_name = _peek_jsonrpc(req_buf)
                self.tracer.record_protocol_error(
                    method=method or "mcp/http",
                    tool_name=tool_name,
                    caller_id=who.id,
                    meta=meta,
                    headers=headers,
                    http_status=status,
                    jsonrpc_error_code=error_code,
                    known_tools=TOOLS,
                    start_ns=start_ns,
                )


async def health(_: Request) -> Response:
    missing = [t for t in toolchain.DOWNLOADED if not toolchain.available(t)]
    return JSONResponse({"status": "ok"} if not missing else {"status": "solvers are missing"}, 503 if missing else 200)


def application(service: Service, tokens: Tokens, tracer: Tracer | None = None) -> Starlette:
    active_tracer = tracer if tracer is not None else Tracer.from_env()
    manager = StreamableHTTPSessionManager(
        protocol(service, tracer=active_tracer),
        json_response=True,
        stateless=True,
        max_request_body_size=LARGEST_REQUEST,
    )

    @contextlib.asynccontextmanager
    async def lifespan(_: Starlette) -> AsyncIterator[None]:
        async with manager.run():
            yield

    return Starlette(
        lifespan=lifespan,
        routes=[Route("/health", health), Route("/mcp", Guard(manager.handle_request, tokens, active_tracer))],
    )


class _Listener(uvicorn.Server):
    """Two share the process, so neither takes the signals."""

    @contextlib.contextmanager
    def capture_signals(self) -> Iterator[None]:
        yield


async def _follow(context: ssl.SSLContext, cert: Path, key: Path) -> None:
    """A renewed certificate counts for new connections."""
    def stamp() -> list[int]:
        return [os.stat(p).st_mtime_ns for p in (cert, key)]

    seen = stamp()
    while True:
        await asyncio.sleep(FOLLOW_SECONDS)
        try:
            if (now := stamp()) != seen:
                ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER).load_cert_chain(cert, key)  # only a matching pair counts
                context.load_cert_chain(cert, key)
                seen = now
        except OSError as error:
            logger.warning("the renewed certificate is not usable yet: %s", error)


async def serve_http(
    service: Service,
    options: argparse.Namespace,
    stop: asyncio.Event | None = None,
    tracer: Tracer | None = None,
) -> None:
    tokens = Tokens(options.tokens)
    tokens.load()  # a wrong file ends the start here
    common: dict[str, Any] = {"host": options.host, "server_header": False, "log_config": None, "timeout_graceful_shutdown": 30}
    files: dict[str, Any] = {} if options.cert is None else {
        "ssl_certfile": options.cert, "ssl_keyfile": options.key, "ssl_ca_certs": str(options.client_ca), "ssl_cert_reqs": ssl.CERT_REQUIRED}
    config = uvicorn.Config(application(service, tokens, tracer), port=options.port, lifespan="on", access_log=False, **common, **files)
    config.load()
    listeners = [_Listener(config)]
    if options.health_port:
        listeners.append(_Listener(uvicorn.Config(Starlette(routes=[Route("/health", health)]), port=options.health_port, access_log=False, **common)))
    stop = stop or asyncio.Event()
    for number in (signal.SIGTERM, signal.SIGINT):
        with contextlib.suppress(ValueError, RuntimeError):
            asyncio.get_running_loop().add_signal_handler(number, stop.set)
    tasks = [asyncio.create_task(one.serve()) for one in listeners]
    follower = asyncio.create_task(_follow(config.ssl, options.cert, options.key)) if config.ssl else None
    logger.info("serving /mcp on %s:%d %s, solvers run in %s", options.host, options.port, "with mutual TLS" if files else "without TLS", process.sandbox())
    stopping = asyncio.create_task(stop.wait())
    await asyncio.wait([stopping, *tasks], return_when=asyncio.FIRST_COMPLETED)
    for one in listeners:
        one.should_exit = True
    try:
        await asyncio.gather(*tasks)
    finally:
        for task in filter(None, (stopping, follower)):
            task.cancel()


def main(argv: list[str] | None = None) -> int:
    env = os.environ.get

    def path(name: str) -> Path | None:
        return Path(value) if (value := env(name)) else None

    parser = argparse.ArgumentParser(prog="logos serve", description="Logos over MCP. Without --http: over stdio, for one local agent.")
    parser.add_argument("--http", action="store_true")
    parser.add_argument("--host", default=env("LOGOS_MCP_HTTP_HOST", "127.0.0.1"))
    parser.add_argument("--port", type=int, default=int(env("LOGOS_MCP_HTTP_PORT", "8300")))
    parser.add_argument("--health-port", type=int, default=int(env("LOGOS_MCP_HEALTH_PORT", "0")), help="/health without TLS, for the kubelet")
    parser.add_argument("--tokens", type=Path, default=path("LOGOS_MCP_AUTH_TOKENS_FILE"))
    parser.add_argument("--cert", type=Path, default=path("LOGOS_TLS_CERT_FILE"))
    parser.add_argument("--key", type=Path, default=path("LOGOS_TLS_KEY_FILE"))
    parser.add_argument("--client-ca", type=Path, default=path("LOGOS_TLS_CLIENT_CA_FILE"))
    parser.add_argument("--spill", type=Path, default=path("LOGOS_SPILL"))
    parser.add_argument("--receipts", type=Path, default=path("LOGOS_RECEIPTS"), help="receipts issued earlier, for proofs that cannot run here")
    parser.add_argument("--upstream", action="append", default=[], metavar="NAME=DIRECTORY")
    parser.add_argument("--solvers", type=int, default=int(env("LOGOS_SOLVERS", "2")), help="how many run at the same time")
    options = parser.parse_args(argv)
    logging.basicConfig(level=logging.INFO, stream=sys.stderr, format="%(asctime)s %(levelname)s %(name)s %(message)s")

    upstream = {name: Path(directory) for name, _, directory in (u.partition("=") for u in options.upstream)}
    service = Service(Catalog(upstream=upstream, stored=options.receipts), options.spill or Path(tempfile.mkdtemp(prefix="logos-results-")), solvers=options.solvers)
    if not options.http:
        async def pipe() -> None:
            server = protocol(service, LOCAL)
            async with stdio_server() as (incoming, outgoing):
                await server.run(incoming, outgoing, server.create_initialization_options())
        anyio.run(pipe)
        return 0
    if options.tokens is None:
        parser.error("HTTP needs --tokens")
    tls = (options.cert, options.key, options.client_ca)
    if any(tls) and not all(tls):
        parser.error("mutual TLS needs --cert, --key and --client-ca")
    if not any(tls) and options.host not in ("127.0.0.1", "::1", "localhost"):
        parser.error("without mutual TLS it listens on this machine only")
    asyncio.run(serve_http(service, options))
    return 0


if __name__ == "__main__":
    sys.exit(main())
