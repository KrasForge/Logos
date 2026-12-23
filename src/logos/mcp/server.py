"""The MCP server. Over HTTP each request stands for itself and carries its token; there are no sessions."""

from __future__ import annotations

import argparse
import asyncio
import contextlib
import logging
import os
import signal
import ssl
import sys
import tempfile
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

LARGEST_REQUEST = 2**21
WHO = "logos.caller"
FOLLOW_SECONDS = 30.0
logger = logging.getLogger("logos.mcp")


class ToolError(Exception):
    """The answer to a call that did not work, fit for the caller."""


def protocol(service: Service, stdio: Caller | None = None) -> Protocol[Any, Any]:
    server: Protocol[Any, Any] = Protocol("logos-mcp", version=__version__)

    def caller() -> Caller:
        if stdio:
            return stdio
        found: Caller = server.request_context.request.scope[WHO]  # type: ignore[union-attr]
        return found

    async def listed() -> list[types.Tool]:
        scopes = caller().scopes
        return [types.Tool(name=t.name, description=t.description, inputSchema=t.schema,
                           annotations=types.ToolAnnotations(readOnlyHint=True, openWorldHint=False))
                for t in TOOLS.values() if t.scope in scopes]

    async def called(name: str, arguments: dict[str, Any]) -> dict[str, Any]:
        return await anyio.to_thread.run_sync(run, service, caller(), name, arguments)

    server.list_tools()(listed)  # type: ignore[no-untyped-call]
    server.call_tool(validate_input=False)(called)  # run() checks the arguments, after the scope
    return server


def run(service: Service, who: Caller, name: str, arguments: dict[str, Any]) -> dict[str, Any]:
    tool, number = TOOLS.get(name), uuid.uuid4().hex[:12]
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
    logger.info("%s %s called %s: %s", number, who.id, name, found.get("status") or found.get("freshness") or "read")
    return found


class Guard:
    """Lets a request through only with a token of the file. It reads no body."""

    def __init__(self, inner: Any, tokens: Tokens) -> None:
        self.inner, self.tokens = inner, tokens

    async def __call__(self, scope: Scope, receive: Receive, send: Send) -> None:
        given = [value for name, value in scope["headers"] if name == b"authorization"]
        kind, _, token = (given[0] if len(given) == 1 else b"").decode("latin-1").partition(" ")
        who = self.tokens.caller(token.strip()) if kind.lower() == "bearer" else None
        if who is None:
            answer = Response(status_code=401, headers={"WWW-Authenticate": "Bearer"})
        elif scope["method"] != "POST":
            answer = Response(status_code=405, headers={"Allow": "POST"})
        else:
            await self.inner({**scope, WHO: who}, receive, send)
            return
        await answer(scope, receive, send)


async def health(_: Request) -> Response:
    missing = [t for t in toolchain.DOWNLOADED if not toolchain.available(t)]
    return JSONResponse({"status": "ok"} if not missing else {"status": "solvers are missing"}, 503 if missing else 200)


def application(service: Service, tokens: Tokens) -> Starlette:
    manager = StreamableHTTPSessionManager(protocol(service), json_response=True, stateless=True, max_request_body_size=LARGEST_REQUEST)

    @contextlib.asynccontextmanager
    async def lifespan(_: Starlette) -> AsyncIterator[None]:
        async with manager.run():
            yield

    return Starlette(lifespan=lifespan, routes=[Route("/health", health), Route("/mcp", Guard(manager.handle_request, tokens))])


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


async def serve_http(service: Service, options: argparse.Namespace, stop: asyncio.Event | None = None) -> None:
    tokens = Tokens(options.tokens)
    tokens.load()  # a wrong file ends the start here
    common: dict[str, Any] = {"host": options.host, "server_header": False, "log_config": None, "timeout_graceful_shutdown": 30}
    files: dict[str, Any] = {} if options.cert is None else {
        "ssl_certfile": options.cert, "ssl_keyfile": options.key, "ssl_ca_certs": str(options.client_ca), "ssl_cert_reqs": ssl.CERT_REQUIRED}
    config = uvicorn.Config(application(service, tokens), port=options.port, lifespan="on", access_log=False, **common, **files)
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
