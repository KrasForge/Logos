---
type: "engine"
title: "Datalog and optimization"
description: "The stratified Datalog engine with its Soufflé cross-check, and exact cut sets, knapsacks and Pareto frontiers with Clingo."
tags: ["datalog", "souffle", "clingo", "optimization"]
verified:
  - by: openwiki/0.11.0
    at: 2026-12-23T23:37:38.757Z
sources:
  - id: openwiki-source-0de219b5010fb8f87bcc9071
    resource: repo://src/logos/runners/datalog.py
  - id: openwiki-source-6c061d1acdd91a523d4f7d2d
    resource: repo://src/logos/runners/optimize.py
generated: { by: "claude-code", at: "2026-12-23T23:37:38.757Z" }
---

# Datalog and optimization

## Datalog checks

`logos check-datalog` takes a `logos.datalog-check-v1`: rules, facts, the outputs that matter and what they are
expected to hold. It makes up to three kinds of comparison, each a claim of its own:

- `matches_golden`: the rules derive exactly the expected rows.
- `souffle_agrees`: Soufflé derives the same from the same program.
- `<engine>_agrees`: what another engine is reported to have derived (`observed`) is the same.

### The rules

Names that start with a capital letter or `_` are variables, `!` or `not` negates, `%` and `//` start a comment, and
`lt`, `le`, `gt`, `ge`, `eq` and `ne` compare two values. Every variable of the head, of a negation and of a comparison
must be bound by a positive literal. Negation inside a recursive cycle is refused, as such a program has no stratified
model. A string and a number have no order, so comparing them with `lt` does not hold.

Evaluation is deterministic: the same input gives the same result and the same reasons. `result.missing_mechanisms`
turns the rows of chosen relations into findings with the facts they rest on.

### A rule that went silent

When an output should hold rows and derives none, the error is `EMPTY_RELATION_REGRESSION`. An empty list of findings
looks like a clean result, but here it is a broken rule. Expecting nothing at all is refused as vacuous.

### Soufflé

Logos writes the program with numbers in place of constants and comparisons as tables, so values of mixed types behave
as in its own engine. If Soufflé cannot run, that claim is unknown and so is the receipt, unless something is refuted.

## Optimization

`logos solve-opt` takes a `logos.opt-problem-v1` of one of three kinds:

| Kind | Answer |
| --- | --- |
| `cutset` | the smallest set of elements that cuts every path |
| `knapsack` | the most valuable selection within a budget |
| `pareto` | the items that no other item dominates |

Clingo finds the optimum and proves it. For cut sets and knapsacks, Logos then takes, among all equally good answers, the
first in the order of the candidates, so the same problem always has the same answer. Items are ordered as given, and
cut elements by name. The answer is checked once more in Python.

- A path without elements cannot be cut. That is refuted, and the path is listed under `uncuttable`.
- With `exact_limit`, a cut set problem with more candidates is solved greedily. The set does cut every path, but a
  smaller one may exist, so the status is `UNKNOWN_OR_TIMEOUT` and `optimal` is false.
- Values or costs that add up to more than 2³¹−1 are refused with `NUMBER_RANGE`; use a coarser unit.
- A problem may have at most 2000 entries, each with its own id.
