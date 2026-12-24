---
type: "reference"
title: "Proof catalogue"
description: "The seven proofs in models/: what each states about Praxis, Metron, Laplace, Oikos and Modulo, its status, and what it only assumes."
tags: ["proofs", "praxis", "metron", "laplace", "oikos", "modulo"]
verified:
  - by: openwiki/0.11.0
    at: 2026-12-23T23:37:38.757Z
sources:
  - id: openwiki-source-caac665a972a4864f5d54651
    resource: repo://models/laplace/SuperblockRecovery.cfg
  - id: openwiki-source-a2795fef96b10db33c1be6be
    resource: repo://models/laplace/SuperblockRecovery.design.cfg
  - id: openwiki-source-6c7c6aac76112f9771a500d0
    resource: repo://models/metron/WapAtomicCommit.cfg
  - id: openwiki-source-e3c824bf6de3aacff9788ef1
    resource: repo://models/metron/WapAtomicCommit.tla
  - id: openwiki-source-d3bd6c04b661b907847c4ee6
    resource: repo://models/modulo/tenant_scoping.py
  - id: openwiki-source-1921cb5f3c7be3ca28b9ef71
    resource: repo://models/oikos/dark_mesh.py
  - id: openwiki-source-fbd87fcb7b577273cad8579c
    resource: repo://models/praxis/ChildDelegation.lean
  - id: openwiki-source-68019c8b0002b2d50101bb9b
    resource: repo://models/praxis/GenerationFencing.cfg
  - id: openwiki-source-6d949f1f054f7c2133f57a94
    resource: repo://models/praxis/GenerationFencing.tla
  - id: openwiki-source-9b4f8335d108b30f250cfb38
    resource: repo://tests/sabotage/test_models.py
generated: { by: "claude-code", at: "2026-12-23T23:37:38.757Z" }
---

# Proof catalogue

`models/bindings.json` lists the proofs. The results below are those that the tests in this repository expect; for the
upstream code as it is today, see [Drift and bindings](drift-and-bindings.md).

| Proof | System | Engine | Result |
| --- | --- | --- | --- |
| `GenerationFencing` | Praxis | TLC | verified for 2 workers and 3 generations |
| `ChildDelegation` | Praxis | Lean | proven |
| `WapAtomicCommit` | Metron | TLC | verified for 3 builds of 2 rows |
| `SuperblockRecovery` | Laplace | TLC | **refuted** for the code as built, verified for the design with a barrier |
| `dark_mesh` | Oikos | Z3 | proven |
| `edge` | Oikos | OPA and Z3 | verified for paths of up to 8 segments |
| `tenant_scoping` | Modulo | Z3 | proven |

A TLA+ model and a Lean file are written by hand after reading the code. They prove the protocol, not the program. The
three Z3 models read the real files.

## Praxis: GenerationFencing

A task is moved to another worker while the old one may still run. Only a result of the current placement is taken over
(`NoZombieCommit`, `AtMostOneCommit`). The committed effect reaches the outside at most once wherever the host crashes
(`EffectAtMostOnce`), and it is taken back at most once (`UndoneAtMostOnce`). The switches `Fenced`, `Reconciled` and
`UndoReconciled` remove one guard each, and the tests expect a counterexample for each.

## Praxis: ChildDelegation

Authority only shrinks on its way down. `delegation_never_widens` shows that no descendant holds a grant that the root
does not cover, and `descendant_permits_only_what_root_permits` that every request it may make, the root may make too.

## Metron: WapAtomicCommit

Write, audit, publish. Whatever a reader is pointed to is complete and has passed its audit, and each row that came in
is published or set aside. A crash between the database transaction and the exported manifest is repaired
(`ManifestCatchesUp`), assuming that the export is eventually tried.

## Laplace: SuperblockRecovery

The checkpoint store has two slots and one superblock. A drive with a write cache may put the superblock on the platter
before the slot it names, and a power cut then loses a checkpoint that was durable. `SuperblockRecovery.cfg` describes
the code as built, without a barrier, and is refuted. `SuperblockRecovery.design.cfg` flushes the cache first and holds.
The loss can be replayed against Laplace's own C code; see [Using a counterexample](../workflows/counterexamples.md).

Because of this proof, `logos check --all` ends with exit code 1. That is the known state, and not a broken setup.

## Oikos: dark_mesh

MCP and debugger ports (8100 to 8350, and 1236) are reached only from the listed namespaces, only with mutual TLS, and
never from outside the cluster. The model also limits who may connect to each application and which of them may reach the
internet. The lists repeat what the policies say, on purpose: whoever opens a connection has to change both.

Assumed: Cilium enforces its policies as documented, and a server that is given a client CA asks for a certificate.

## Oikos: edge

No request passes OPA without a genuine token except to public routes, administration needs the admin role, viewers
cannot write, and no path passes that Tomcat could read differently. It also checks that every way to Modulo's backend
asks OPA and that the route is closed when OPA does not answer.

Assumed: OPA's `io.jwt.decode_verify`, Envoy and Envoy Gateway do what they document.

## Modulo: tenant_scoping

Every `@Query` of the note, tag and link repositories implies that the row belongs to the tenant of the request. Queries
that Spring derives from a method name carry no annotation, so this proof **does not cover them**. Assumed:
`tenant.ownerId` is the caller, and Spring runs the text of the annotation.

## Adding a proof

1. Put the model into `models/<system>/`. Name what it assumes at the top.
2. Say what must be possible as well as what must not happen.
3. Add a binding with the proof files and the upstream files it speaks about, and record their digests with `--rebind`.
4. Add to `tests/sabotage/test_models.py` that it holds, and each way it is known to break.
