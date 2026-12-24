---
type: "concept"
title: "Receipts and contracts"
description: "The six JSON contracts, the four statuses, what a receipt promises, and how digests make receipts and counterexamples comparable."
tags: ["receipts", "contracts", "status", "digests"]
verified:
  - by: openwiki/0.11.0
    at: 2026-12-23T23:37:38.757Z
sources:
  - id: openwiki-source-98a67479e749e7454ec713cd
    resource: repo://src/logos/contracts.py
  - id: openwiki-source-b288b199dd28495efde54739
    resource: repo://src/logos/counterexample/__init__.py
  - id: openwiki-source-aa5007fdd1782702d27e941a
    resource: repo://src/logos/receipt.py
  - id: openwiki-source-8d051cb4ad7ddaf2299b335a
    resource: repo://src/logos/runners/smt.py
  - id: openwiki-source-b45029e264cf7441a4536b1b
    resource: repo://src/logos/runners/statemachine.py
generated: { by: "claude-code", at: "2026-12-23T23:37:38.757Z" }
---

# Receipts and contracts

## Statuses

From best to worst:

| Status | Meaning |
| --- | --- |
| `PROVEN_UNBOUNDED` | holds without any bound: a Lean proof, a Z3 result without a declared bound, an exact optimum |
| `VERIFIED_BOUNDED` | holds within the bounds that the receipt names, for example one finite TLA+ instance |
| `UNKNOWN_OR_TIMEOUT` | nothing is known: no answer in time, a missing tool, an input that cannot be read, or a vacuous one |
| `REFUTED` | false, with a counterexample |

A receipt is as good as its worst claim. Only the first two pass. Read `bounds` next to `VERIFIED_BOUNDED`: a verified
model with three generations says nothing about four.

## Nothing passes that says nothing

A specification that allows nothing satisfies every property. Each engine therefore looks for signs of an empty
statement and answers `VACUOUS_SPEC_ERROR`: no first state, no step ever taken, an action that never happens (TLC),
assumptions that contradict each other (Z3), no theorem (Lean), or no expected rows (Datalog). A deadlock that the
model does not declare as its end is refuted with the same code.

## What is in a receipt

`logos.receipt-v1` names the subject with a digest of its content and files, the backend with its version, digest and
kind of sandbox, the status, the bounds, each claim, statistics, the counterexample, the error, the time and the
duration. `receipt.issue` validates it against its schema before anybody sees it.

`receipt_id` is the digest of everything else in the receipt, and `genuine` recomputes it. This shows that a receipt was
changed after it was issued. It is **not a signature**: whoever can write a receipt can also compute a matching id.

## Digests

`contracts.canonical` writes JSON with sorted keys, no extra spaces and no NaN; `digest` is SHA-256 over those bytes.
The digest of a counterexample leaves out which engine found it and whether it is minimal, so two engines that find the
same run agree on its digest.

## The contracts

| Contract | Holds |
| --- | --- |
| `logos.model-v1` | a finite state machine: variables, first states, actions, properties |
| `logos.datalog-check-v1` | rules, facts and the expected result |
| `logos.opt-problem-v1` | a cut set, knapsack or Pareto problem |
| `logos.receipt-v1` | the result of a check |
| `logos.counterexample-v1` | one run that breaks a property |
| `logos.binding-v1` | which files each proof speaks about |

The files in `schemas/` are the interface for clients. `scripts/gen_schemas.py` writes them; change the script, run it,
and commit both. A test compares them. Documents that do not fit are refused with `INVALID_DOCUMENT` and the place.
