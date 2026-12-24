---
type: "integration"
title: "MCP server"
description: "The tools Logos offers to agents and gates, their scopes, long results, tokens, mutual TLS and settings."
tags: ["mcp", "server", "security", "tokens", "tls"]
verified:
  - by: openwiki/0.11.0
    at: 2026-12-23T23:37:38.757Z
sources:
  - id: openwiki-source-4de96e6a7457ee76ce722503
    resource: repo://src/logos/mcp/access.py
  - id: openwiki-source-0674cf0b548ab5840ec26717
    resource: repo://src/logos/mcp/server.py
  - id: openwiki-source-d6748203dc0a4492f258fd87
    resource: repo://src/logos/mcp/tools.py
generated: { by: "claude-code", at: "2026-12-23T23:37:38.757Z" }
---

# MCP server

`logos serve` speaks MCP over stdio for one local agent, which gets every scope. `logos serve --http` serves many callers
at `/mcp`, by default on port 8300. Each HTTP request stands for itself and carries its token; there are no sessions.
The server needs the package extra `server`.

## Tools

| Tool | Scope | Does |
| --- | --- | --- |
| `run_model_check` | `logos:prove` | checks a `logos.model-v1`, TLA+ text, or a stored proof |
| `run_z3_check` | `logos:prove` | decides SMT-LIB text or a stored proof |
| `run_lean_proof` | `logos:prove` | builds and audits Lean modules or a stored proof |
| `verify_datalog_equivalence` | `logos:check` | compares Datalog results |
| `solve_cutset_or_frontier` | `logos:check` | solves a cut set, knapsack or Pareto problem |
| `check_contract_drift` | `logos:check` | says whether stored proofs hold and are fresh |
| `read_result` | `logos:check` | reads a long result by page, or exports a counterexample |

A caller sees only the tools of its scopes. A check that cannot be made is answered with an unknown receipt. A wrong
argument or a missing scope is a tool error.

### Long results

An answer over 2 KiB is stored under its digest, and the caller gets a summary with the status, receipt id, first failed
claims and the digest. `read_result` returns the rest in parts of 1500 characters. The server keeps the newest 1000
results; after that the check has to be run again.

### Gates

`check_contract_drift` takes `observed`: repository, path and digest as the caller sees them. A file that nobody looked
at makes the proof `UNCHECKED`, not `FRESH`. `promotable` is true only if every chosen proof holds and is fresh. With
`run: false` only the files are compared, and the answer is never promotable.

## Security over HTTP

- **Tokens** come from a JSON file: `{"<token>": {"client_id": "...", "scopes": ["logos:check"]}}`. A token has at least
  32 characters. The file must not be accessible to everybody. Changes count from the next request on, and a file that
  cannot be read lets nobody in. At the start, such a file stops the server.
- **Mutual TLS** needs the certificate, the key and the client CA together. Without them the server listens only on the
  local machine. A renewed certificate is picked up without a restart.
- `/health` needs no token and answers 503 while a downloaded solver is missing. `--health-port` serves it without TLS for
  a kubelet that has no client certificate.
- Requests are limited to 2 MiB.

## Limits

Two solvers run at the same time unless `--solvers` says otherwise; further calls wait. A call may ask for up to 300
seconds. The default is 60 for text from clients, which runs with 2048 MiB; stored proofs use their engine's own default. Lean text needs the real sandbox.

## Settings

| Option | Variable |
| --- | --- |
| `--host`, `--port` | `LOGOS_MCP_HTTP_HOST`, `LOGOS_MCP_HTTP_PORT` |
| `--health-port` | `LOGOS_MCP_HEALTH_PORT` |
| `--tokens` | `LOGOS_MCP_AUTH_TOKENS_FILE` |
| `--cert`, `--key`, `--client-ca` | `LOGOS_TLS_CERT_FILE`, `LOGOS_TLS_KEY_FILE`, `LOGOS_TLS_CLIENT_CA_FILE` |
| `--spill` | `LOGOS_SPILL` |
| `--receipts` | `LOGOS_RECEIPTS` |
| `--solvers` | `LOGOS_SOLVERS` |
| `--upstream NAME=DIRECTORY` | none |

`--receipts` names stored receipts for proofs that cannot run where the server is; see
[Image and CI](../operations/image-and-ci.md).
