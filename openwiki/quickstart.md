---
type: guide
title: "Logos quickstart"
description: "What Logos is, how to install and run it, what its exit codes mean, and which wiki page answers which question."
tags: ["quickstart", "cli", "setup"]
verified:
  - by: openwiki/0.11.0
    at: 2026-12-23T21:24:33.435Z
sources:
  - id: openwiki-source-9c06bd9d7d25770709e07c7c
    resource: repo://.mise.toml
  - id: openwiki-source-ba91634c7bb692f7c3239c9f
    resource: repo://src/logos/catalog.py
  - id: openwiki-source-6cae2b9567f23bde5a33cf0b
    resource: repo://src/logos/cli.py
  - id: openwiki-source-aa5007fdd1782702d27e941a
    resource: repo://src/logos/receipt.py
  - id: openwiki-source-d586d35020c0a875a62a8f8a
    resource: repo://src/logos/runners/tlavalue.py
generated: { by: "claude-code", at: "2026-12-23T21:24:33.435Z" }
---

# Logos quickstart

Logos checks claims about the KrasForge systems with solvers and model checkers, and records each answer in a
*receipt*: what was checked, by which solver, within which bounds, and what came out. When a claim is false it gives
the run, packet or row that breaks it. It also knows which files of the other repositories each proof was made for, so
it can say when a proof no longer speaks about the code.

## Set up

```sh
mise install && mise run setup   # Python 3.12, uv, Java 21, the Python packages, the pinned solvers
mise run check                   # ruff, mypy and all tests
```

Without mise: `uv sync --all-extras`, then `uv run logos toolchain install`. Java is needed for TLC and Apalache.
Python 3.11 is the oldest version that works. `logos toolchain status` lists what is installed.

## Commands

| Question | Command |
| --- | --- |
| Does this specification, proof or model hold? | `logos check FILE...` (`.tla`, `.lean`, `.smt2`, `.json`, or a model in `models/*.py`) |
| Do all proofs of this repository hold? | `logos check --all --upstream Oikos=DIR --upstream Modulo=DIR` |
| Do the proofs still speak about the code? | `logos drift --upstream NAME=DIR ...` |
| What is the best choice? | `logos solve-opt problem.json` |
| Do these Datalog rules derive what they should? | `logos check-datalog check.json` |
| Can I run this counterexample elsewhere? | `logos trace receipt.json --to text\|pytest\|laplace\|audit-core` |
| How do agents ask? | `logos serve` (MCP) |

`--json` prints the whole result, and `--receipts DIRECTORY` also writes the receipts of a check to files.

Two things are easy to miss:

- `logos check` sends a `logos.model-v1` document to TLC by default. TLC takes only invariants; for `reachable` and
  `can_reach` properties use `--backend logos`.
- `--memory-mb` counts only together with `--timeout`. Without `--timeout`, each runner uses its own default limits.

## Exit codes

| Code | Meaning |
| --- | --- |
| 0 | verified, or fresh |
| 1 | refuted |
| 2 | stale: a file behind a proof has changed |
| 3 | unknown, timed out, vacuous or not checkable |

A check that cannot be made is never a pass. In a gate, treat everything but 0 as a stop.

## Where to read on

- How the parts fit together: [Architecture](architecture/overview.md)
- What a status or a receipt promises: [Receipts and contracts](concepts/receipts.md)
- The engines: [State machines](engines/state-machines.md), [Z3 and policies](engines/z3-policies.md),
  [Lean](engines/lean.md), [Datalog and optimization](engines/datalog-and-optimization.md)
- What is proven, and what is only assumed: [Proof catalogue](proofs/catalogue.md)
- An upstream repository changed: [Drift and bindings](proofs/drift-and-bindings.md)
- Something was refuted: [Using a counterexample](workflows/counterexamples.md)
- Agents and gates: [MCP server](integrations/mcp-server.md)
- Solvers, isolation and the container: [Toolchain and sandbox](operations/toolchain-and-sandbox.md),
  [Image and CI](operations/image-and-ci.md)
- Changing Logos itself: [Tests](testing/tests.md)
