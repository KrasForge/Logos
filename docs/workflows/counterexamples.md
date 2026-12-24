---
type: "workflow"
title: "Using a counterexample"
description: "How to read a refutation and turn it into a pytest module, a Laplace fault transcript or an audit-core scaffold."
tags: ["counterexample", "trace", "replay", "pytest", "laplace"]
verified:
  - by: openwiki/0.11.0
    at: 2026-12-23T23:37:38.757Z
sources:
  - id: openwiki-source-27a55a71f98853599b74c39a
    resource: repo://models/laplace/replay/replay.c
  - id: openwiki-source-1b534f914265a43d6254f455
    resource: repo://models/laplace/replay/replay.py
  - id: openwiki-source-303dd0350db5fb3d67228389
    resource: repo://src/logos/counterexample/export.py
generated: { by: "claude-code", at: "2026-12-23T23:37:38.757Z" }
---

# Using a counterexample

Every engine writes a refutation as `logos.counterexample-v1`: the model, the property, the kind and a list of steps,
each with an action and a state. For a state machine the steps are a run. For a policy there is one step with the witness,
such as a packet that gets through. A liveness violation also names the step from which the run repeats.

## Look at it

```sh
logos check models/laplace/SuperblockRecovery.tla --receipts out
logos trace out/SuperblockRecovery.json
```

`logos trace` takes a receipt or a bare counterexample. The default, `text`, shows for each step only what changed. Look
at `minimal` first: when it is true, no shorter run breaks the property, so every step in it matters.

## Turn it into something else

| `--to` | Result |
| --- | --- |
| `text` | readable steps |
| `pytest` | a test module that replays the schedule |
| `laplace` | a `fault-transcript-v1` with each action and its changes |
| `audit-core` | a hypothesis with preconditions, steps and the expected violation |

An export first compares the counterexample with its digest and refuses one that was edited.

### pytest

The generated module needs a fixture named `logos_replay` from the repository under test. It gets the schedule, performs
each step on the real code and returns whether the property was violated. The test passes when the real code does **not**
break. This settles the question that a model cannot: is it the code or the model that is wrong?

### Laplace

`fault-transcript-v1` is a proposal by Logos, because Laplace has no such format yet. For `SuperblockRecovery` there is a
replay that compiles Laplace's own `kernel/snapshot_store.c` against a simulated drive with a write cache:

```sh
logos trace out/SuperblockRecovery.json --to laplace --output transcript.json
python models/laplace/replay/replay.py transcript.json ../Laplace
```

Exit code 1 means that the real code loses the checkpoint as the model says, 0 that it does not, and 2 that the code does
not write what the schedule expects. A 2 is a sign that the model and the code have drifted apart.

## Then

If the code is wrong, fix it upstream, keep the exported test there, and rebind the proof afterwards. If the model is
wrong, fix the model and add the mistake to the sabotage tests; see [Tests](../testing/tests.md).
