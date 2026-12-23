---
type: "engine"
title: "State machines: Logos, TLC and Apalache"
description: "The three checkers for state machines, what each can say, how their bounds differ and how neutral models are lowered to TLA+."
tags: ["tla", "tlc", "apalache", "model-checking"]
verified:
  - by: openwiki/0.11.0
    at: 2026-12-23T23:37:38.757Z
sources:
  - id: openwiki-source-ba91634c7bb692f7c3239c9f
    resource: repo://src/logos/catalog.py
  - id: openwiki-source-b45029e264cf7441a4536b1b
    resource: repo://src/logos/runners/statemachine.py
  - id: openwiki-source-457a35d5f7a558e649eee4e5
    resource: repo://src/logos/runners/tla.py
  - id: openwiki-source-d586d35020c0a875a62a8f8a
    resource: repo://src/logos/runners/tlavalue.py
generated: { by: "claude-code", at: "2026-12-23T23:37:38.757Z" }
---

# State machines: Logos, TLC and Apalache

| Checker | Input | Looks at | Answers |
| --- | --- | --- | --- |
| Logos' own (`logos`), the default for a model | `logos.model-v1` | every reachable state, breadth first | invariants, `reachable`, `can_reach`, deadlock |
| TLC (`tlc`), the default for `.tla` | TLA+, or a lowered model | every state of a finite instance | invariants, temporal properties, deadlock |
| Apalache (`apalache`) | TLA+, or a lowered model | every run up to `--length`, symbolically | invariants, deadlock |

## Logos' own checker

It answers what TLA+ cannot state directly: `can_reach` means that from every state where `from` holds, a state with
`expr` stays reachable. This needs no fairness assumption.

The search is breadth first, so a counterexample is a shortest one. It is strict about its input: expressions that mix
types are refused, and an action that sets a variable outside its declared domain ends the check with `OUT_OF_DOMAIN`.
The limit is one million states unless the model sets `max_states`. With `max_depth` the exploration may be incomplete;
then a state that was not reached is reported as unknown, never as unreachable.

## TLC

TLC runs a `.tla` with the `.cfg` beside it, or with the one given by `--cfg`. Modules beside the specification that it
extends or instantiates are copied along and are part of the digest. TLC gets **one worker** on purpose: only then is
its first counterexample a shortest one.

A run counts as verified only when TLC says that it completed, some step was taken, and every action happened at least
once. An action that never happens usually means a guard that is always false, so it is `VACUOUS_SPEC_ERROR`. The bounds
of the receipt hold the depth, the number of states and the name of the instance.

## Apalache

Apalache needs type annotations (`\* @type: ...`). It checks all runs up to the given length, so its result is never
exhaustive. Temporal properties are not checked, and the receipt lists them under `not_checked`. Its counterexamples
have no action names; the steps show `?`.

## Lowering a neutral model

`run_lowered` writes a `logos.model-v1` as a TLA+ module and checks it with TLC or Apalache, as a second opinion on
Logos' own checker. Names are translated back, so the receipt speaks about the model. Only invariants can be lowered;
`reachable` and `can_reach` are refused with `UNSUPPORTED`. The tests compare Logos and TLC on random models.

## Choosing

Write a TLA+ specification when the protocol has structure such as sets, sequences or several processes, as the models
in the [proof catalogue](../proofs/catalogue.md) do. Use `logos.model-v1` when a program or an agent generates the
model, or when the question is whether a way out always remains.
