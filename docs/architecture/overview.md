---
type: "architecture"
title: "Architecture"
description: "How a check travels from the command line or the MCP server through the catalog and a runner to a validated receipt."
tags: ["architecture", "catalog", "runners"]
verified:
  - by: openwiki/0.11.0
    at: 2026-12-23T23:37:38.757Z
sources:
  - id: openwiki-source-ba91634c7bb692f7c3239c9f
    resource: repo://src/logos/catalog.py
  - id: openwiki-source-aa5007fdd1782702d27e941a
    resource: repo://src/logos/receipt.py
generated: { by: "claude-code", at: "2026-12-23T23:37:38.757Z" }
---

# Architecture

Logos is one Python package, `src/logos`, with two ways in: the command `logos` and an MCP server. Both use the same
catalog and the same runners, so both give the same receipts.

```mermaid
flowchart LR
  CLI[logos command] --> CAT[catalog]
  MCP[MCP tools] --> CAT
  MCP --> RUN
  CAT --> RUN[runners]
  RUN --> BOX[sandboxed solver process]
  RUN --> REC[validated receipt]
  REC --> EXP[counterexample exports]
  CAT --> DRIFT[drift]
  DRIFT --> BIND[models/bindings.json]
```

## The layers

- **Contracts** (`contracts.py`, `schemas/`): six JSON formats, their validation, canonical bytes and digests. See
  [Receipts and contracts](../concepts/receipts.md).
- **Runners** (`runners/`): one module per kind of engine. Each turns a solver's answer into an `Outcome`.
  `runners/process.py` starts external solvers with limits and, where possible, in a sandbox.
- **Receipts** (`receipt.py`): `issue` runs a check and writes down what happened.
- **Lowering** (`lower/`): translators from Cilium, Rego and JPQL to Z3. See [Z3 and policies](../engines/z3-policies.md).
- **Catalog** (`catalog.py`): the proofs of this repository, how each is run, and its last receipt.
- **Drift** (`drift.py`): compares upstream files with the digests in `models/bindings.json`.

## How a file finds its engine

`catalog.check_file` decides by the suffix: `.tla` goes to TLC or Apalache, `.lean` to Lean, `.smt2` to Z3, and `.json`
to the engine that its `contract` field names. A `.py` file is a model that reads another repository. It names that
repository in a line `UPSTREAM = "..."`, and the check fails with `UPSTREAM_UNAVAILABLE` unless a checkout is given.

## Errors and answers

Runners raise `LogosError` with a code when a check cannot be made. `receipt.issue` turns that into a receipt with the
status `UNKNOWN_OR_TIMEOUT` and the code, so a caller always gets an answer that a gate can judge, and never a pass by
accident. Errors outside a check, such as a file that does not exist, end the command with exit code 3.

## The catalog

`Catalog` runs a proof once per content. Its key is the proof's name with the digests of its files, so an edited proof
runs again, while asking about its freshness stays cheap. A receipt that ended with `TIMEOUT` or `TOOL_UNAVAILABLE` is
not kept, because the next try may succeed. There is one lock per proof, so two callers do not run the same one twice.

A catalog can start with stored receipts. The container uses this for proofs that need a checkout it does not have.
Only receipts whose content still matches their id are taken.

`Catalog.freshness` joins two questions: does the proof hold, and does it speak about the code as it is? The result is
`promotable` only when every chosen proof was run, is `FRESH` and has a passing status.

## Direction of knowledge

The engine in `src/logos` does not know its clients. What Logos knows about Oikos, Praxis, Metron, Laplace or Modulo
lives in `models/`. A test
refuses any import from them (`test_logos_knows_no_client`). To cover a new system,
add a model and a binding instead of a special case in the engine; see [Proof catalogue](../proofs/catalogue.md).
