---
type: "engine"
title: "Lean proofs"
description: "How Logos builds a Lean 4 proof, checks it a second time and audits the axioms it rests on."
tags: ["lean", "proofs", "axioms"]
verified:
  - by: openwiki/0.11.0
    at: 2026-12-23T23:37:38.757Z
sources:
  - id: openwiki-source-d4c6bb5c6d42725869473c5f
    resource: repo://src/logos/audit/Axioms.lean
  - id: openwiki-source-7dac98f36cacce4fb5501de0
    resource: repo://src/logos/runners/lean.py
generated: { by: "claude-code", at: "2026-12-23T23:37:38.757Z" }
---

# Lean proofs

A file that Lean accepts can still prove nothing: `sorry`, an axiom of one's own, or a declaration that never passed the
kernel. `runners/lean.py` therefore takes three steps.

1. **Build** each module, in the order of its imports. A failure is `PROOF_REJECTED`.
2. **Check again** with `leanchecker`, Lean's independent checker, on the compiled files.
3. **Audit** with `audit/Axioms.lean`, which walks from every constant of the modules to all axioms it rests on. The
   source files are deleted first, and the audit reads compiled files without running their code, so a proof cannot
   influence what is said about it.

## What is accepted

Only `propext`, `Classical.choice` and `Quot.sound`, which Lean's own library is built on. Anything else, including
`sorryAx` and `Lean.trustCompiler`, refutes the proof with `UNPROVEN_AXIOM`. The counterexample names a constant and the
axioms behind it, even when the gap is in an imported module. A file without a theorem is `VACUOUS_SPEC_ERROR`.

A result that passes is `PROVEN_UNBOUNDED`, with one claim per theorem.

## Imports

`Init`, `Std` and `Lean` come with Lean. Every other import must be a module beside the file, or be sent along by the
client. Mathlib is not available. Circular imports and names that shadow Lean's own modules are refused.

## Text from clients

Lean runs code while it reads a file. Modules that arrive over MCP are therefore built only when Bubblewrap works;
otherwise the answer is `SANDBOX_REQUIRED`. Proofs of this repository also run with resource limits alone. Memory is
limited with Lean's own `--memory`, because Lean maps its library into its address space.

## Writing a proof here

State what the definitions stand for, as `models/praxis/ChildDelegation.lean` does for each condition in the code, and
add a theorem that shows the statement is not empty. That file ends with `narrowing_exists`: a real, strict narrowing.
Then bind the upstream files; see [Drift and bindings](../proofs/drift-and-bindings.md).
