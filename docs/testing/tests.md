---
type: "testing"
title: "Tests"
description: "How the tests are organized, why missing solvers stop the run, and how sabotage tests show that each proof can fail."
tags: ["testing", "sabotage", "fixtures", "pytest"]
verified:
  - by: openwiki/0.11.0
    at: 2026-12-23T23:37:38.757Z
sources:
  - id: openwiki-source-05ccef8d4cf1698187f20464
    resource: repo://pyproject.toml
  - id: openwiki-source-f0a6e7dc03522b2682f88655
    resource: repo://tests/conftest.py
  - id: openwiki-source-9b4f8335d108b30f250cfb38
    resource: repo://tests/sabotage/test_models.py
generated: { by: "claude-code", at: "2026-12-23T23:37:38.757Z" }
---

# Tests

```sh
mise run check                          # ruff, mypy, all tests
uv run pytest tests/test_smt.py         # one engine
uv run pytest tests/sabotage            # every model, and every way it is known to break
LOGOS_CHECKOUTS=.. uv run pytest        # also the tests that need other repositories beside this one
```

The tests run in six processes, since each may start a JVM or Lean. On a machine with little memory use `-n 2`.

## What is where

| Files | About |
| --- | --- |
| `test_contracts.py` | schemas, receipts, pins, drift, promotion |
| `test_statemachine.py`, `test_tla.py` | the state machine checkers |
| `test_smt.py` | Z3, the sandbox, the Cilium and JPQL translators |
| `test_lean.py`, `test_datalog.py`, `test_optimize.py` | the other engines |
| `test_cli.py` | limits and default engines of the command |
| `test_mcp.py` | tools, tokens, HTTP, mutual TLS, stdio |
| `sabotage/test_models.py` | the proofs in `models/` |

## Sabotage tests

A proof that cannot fail is worth nothing. For each model, `tests/sabotage/test_models.py` expects that it holds and then
breaks something: it switches off a guard in a TLA+ configuration, opens a network policy, removes a tenant check, hides a
`sorry` in an imported module. Each test names the property that has to break, and for protocols also the exact run.

The policy tests change copies of the upstream files in `tests/fixtures/upstream`. The fixture `edited` stops with an
error when the text to be replaced is no longer there, so a sabotage cannot quietly do nothing after an update.

## Two engines, one answer

Random models are checked with both Logos and TLC, and random Datalog programs with both Logos and Soufflé. Selections
are compared with an exhaustive search.

## Missing tools and repositories

A test marked `tool(...)` needs those solvers. If one is missing, the **whole run stops** and is not skipped, because
without its solver a test says nothing. Tests that use the fixture `checkout` need another repository and are skipped
unless `LOGOS_CHECKOUTS` names a directory that holds it. A normal run shows a few such skips.

## What to run for a change

| Change | Run |
| --- | --- |
| a model or a fixture | `tests/sabotage`, and `test_contracts.py` for the bindings |
| a runner or translator | its own test file and `tests/sabotage` |
| a schema | `scripts/gen_schemas.py`, then `test_contracts.py` |
| the Dockerfile, the lock or the sandbox | `scripts/offline.sh` as well |
