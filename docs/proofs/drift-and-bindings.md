---
type: "workflow"
title: "Drift and bindings"
description: "How models/bindings.json ties proofs to upstream files, what FRESH, STALE and UNCHECKED mean, and when to rebind."
tags: ["drift", "bindings", "freshness", "rebind"]
verified:
  - by: openwiki/0.11.0
    at: 2026-12-23T23:37:38.757Z
sources:
  - id: openwiki-source-6cae2b9567f23bde5a33cf0b
    resource: repo://src/logos/cli.py
  - id: openwiki-source-3f5b5316b793ac1afc29543a
    resource: repo://src/logos/drift.py
generated: { by: "claude-code", at: "2026-12-23T23:37:38.757Z" }
---

# Drift and bindings

A proof speaks about the code it was made for. `models/bindings.json` (`logos.binding-v1`) records for each proof the
digests of its own files, and for each upstream repository a commit and the digests of the files the proof is about.

## States

| State | Meaning |
| --- | --- |
| `FRESH` | every file has the recorded digest |
| `STALE` | a file changed or is gone, or the receipt does not belong to this proof |
| `UNCHECKED` | nobody could look: no checkout or digest was given |

The report as a whole is stale if anything is stale, then unchecked if anything is unchecked. An empty report is
unchecked, so a mistyped name never looks fresh. A receipt that was changed after it was issued is stale.

## Checking

```sh
logos drift --upstream Praxis=../Praxis --upstream Oikos=../Oikos
logos drift --only dark_mesh --upstream Oikos=../Oikos --receipt receipts/dark_mesh.json
```

Repositories that are not given are reported as unchecked. The exit code is 0 for fresh, 2 for stale and 3 for
unchecked. The comparison is by content, not by commit: a new upstream commit that does not touch the bound files
changes nothing.

## Rebinding

`STALE` does not mean that the proof is wrong. It means that nobody has compared it with the new code.

1. Read what changed upstream in the listed files since the recorded commit.
2. If the protocol or the rule changed, change the model. A Z3 model reads the files itself, but its lists of allowed
   peers and routes are written by hand and may need the same change.
3. Run the proof against the new files: `logos check models/oikos/dark_mesh.py --upstream Oikos=../Oikos`.
4. Accept the files:
   `logos drift --rebind --only dark_mesh --upstream Oikos=../Oikos`.
5. If the files are also in `tests/fixtures/upstream`, copy them there. A test keeps the fixtures and bindings in step.

`--rebind` records whatever is there; it proves nothing. It is a statement by a person who has looked, so it must not run
automatically. Name the proof with `--only`: without it, all proofs are rebound and every upstream repository is needed.
Use a checkout of the merged commit, because that commit is recorded too.

## In a gate

A gate needs both answers: the proof holds, and it is fresh. The MCP tool `check_contract_drift` gives them together as
`promotable`. The caller sends the digests it sees, so Logos needs no access to the repository; see
[MCP server](../integrations/mcp-server.md).
