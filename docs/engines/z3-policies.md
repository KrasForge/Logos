---
type: "engine"
title: "Z3 and policy models"
description: "How Logos runs Z3 on SMT-LIB text and on Python models that read real Cilium, Rego and JPQL files, and why unknown constructs are errors."
tags: ["z3", "smt", "cilium", "rego", "jpql", "policies"]
verified:
  - by: openwiki/0.11.0
    at: 2026-12-23T23:37:38.757Z
sources:
  - id: openwiki-source-b00f499af673217f83fcd94b
    resource: repo://src/logos/lower/cilium.py
  - id: openwiki-source-37b55cd0356c7d9a25ff1742
    resource: repo://src/logos/lower/jpql.py
  - id: openwiki-source-74e54784186a94b37105302c
    resource: repo://src/logos/lower/rego.py
  - id: openwiki-source-8d051cb4ad7ddaf2299b335a
    resource: repo://src/logos/runners/smt.py
generated: { by: "claude-code", at: "2026-12-23T23:37:38.757Z" }
---

# Z3 and policy models

## The two kinds of statements

A Z3 check has things that must **never** happen and things that must be **possible**. The first need a proof that no
solution exists; the second need one solution. The second kind matters as much: a policy that refuses everything would
satisfy every prohibition.

In SMT-LIB text these are Boolean constants whose names start with `violation` and `probe`. The assertions describe the
system. At least one `violation...` has to be mentioned:

```smt2
(declare-const x Int)
(declare-const violation_negative Bool)
(declare-const probe_large Bool)
(assert (>= x 1))
(assert (= violation_negative (< x 0)))
(assert (= probe_large (> x 100)))
```

Only declarations, definitions, `assert`, `set-logic` and `set-info` are accepted. Commands that could read or write
files are refused before Z3 sees the text.

## Models in Python

A model in `models/*.py` has a function `problem(root)` that reads the **real files** of a checkout and returns a
`Problem`: assumptions, `never`, `possible`, and `facts` that Python decided itself. `Sources` records the digest of every
file it reads. These models are programs, so only those of this repository are run; the MCP server accepts SMT-LIB text
from clients, but no Python.

A result is `PROVEN_UNBOUNDED` unless the model declares bounds. When several statements are broken, the receipt prefers
a witness, something that gets through, over something that is missing. Each statement gets a share of the time limit, and
an undecided one makes the result unknown.

## The translators

All three follow one rule: **a construct without a model is an error, never a guess**. They raise `Unsupported`, and the
models turn that into a refuted fact such as "the network policies can be modelled". A new field in a policy therefore
stops the proof until somebody has thought about it.

### Cilium (`lower/cilium.py`)

Describes one connection between two endpoints. A flow is possible when neither side's policies drop it. An endpoint
that no policy with default deny selects is open. Address ranges apply only to what is outside the cluster, because
Cilium knows pods by identity. IPv6 ranges are not modelled.

### Rego (`lower/rego.py`)

`opa eval --partial` first reduces the policy to conditions on the request; the translator interprets that remainder. The
request is entirely the attacker's choice, with a path of at most eight segments. A token counts as genuine only if the
policy verifies it with the provider's keys, RS256, and the expected issuer and audience, and takes it from the
`Authorization` header. Any weaker check is treated as one the attacker may pass.

### JPQL (`lower/jpql.py`)

Reads the condition after `WHERE` with its ANDs, ORs, NOTs and brackets. Equality between columns and parameters is kept.
Every other test becomes a free Boolean, so a proof never leans on it. Statements inside statements are refused.

## Isolation

Z3 runs in a process of its own with time and memory limits, like the external solvers; see
[Toolchain and sandbox](../operations/toolchain-and-sandbox.md).
