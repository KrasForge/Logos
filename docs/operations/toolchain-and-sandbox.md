---
type: "operations"
title: "Toolchain and sandbox"
description: "Pinned solvers and their digests, where they are installed, and how solver processes are isolated and limited."
tags: ["toolchain", "sandbox", "bubblewrap", "solvers"]
verified:
  - by: openwiki/0.11.0
    at: 2026-12-23T23:37:38.757Z
sources:
  - id: openwiki-source-0b42ca46e5e4ba388b80367e
    resource: repo://src/logos/runners/process.py
  - id: openwiki-source-2d2bff70e58c9b840ade4fe3
    resource: repo://src/logos/toolchain.py
generated: { by: "claude-code", at: "2026-12-23T23:37:38.757Z" }
---

# Toolchain and sandbox

## Pinned solvers

`toolchain.lock.json` holds the version of every solver. TLC, Apalache, Lean, Soufflé and OPA are downloads, each with an
address and a SHA-256 digest. Z3 and Clingo are Python packages.

`logos toolchain install` downloads what is missing, compares each file with its digest before unpacking it, and moves the
finished directory into place. A wrong digest is `TOOL_DIGEST_MISMATCH`. The solvers go to
`~/.local/share/logos/toolchain`, or to `LOGOS_TOOLCHAIN` if it is set.

Logos never takes a solver from `PATH`, because nobody would know its version. A missing one is `TOOL_UNAVAILABLE`. Java
is the exception: it comes from the system. The receipt names the version of the solver and the digest of its entry
file.

To update a solver, change its version, address and digest in the lock and its version in `.mise.toml`; for Z3 and Clingo,
also `pyproject.toml` and `uv.lock`. `test_the_pins_agree` keeps them in step. A new TLC or Lean can change its output,
which the runners read, so run all tests.

## Isolation

`runners/process.py` starts the external solvers and the Z3 process. With Bubblewrap the solver sees system libraries,
the toolchain, its Python environment, its working directory and what a model may read. It sees nothing else of the
home directory and has no network. The environment is reduced to a few variables, so no secrets are passed on.

Bubblewrap needs user namespaces. Logos tries it once per process; where it does not work, or with
`LOGOS_SANDBOX=rlimit`, only resource limits remain. Each receipt says which of the two it was, under `backend.sandbox`.
Lean text from a client is refused without Bubblewrap.

Clingo and Logos' own state machine and Datalog engines run inside the Python process. They execute no code from their
input.

## Limits

The usual limits are 60 seconds and 4096 MiB; Lean, Apalache and Python models get 300 seconds. `--timeout` and
`--memory-mb` change one without the other. When the time is up, the
whole process group is killed and the result is `TIMEOUT`. Memory is limited by address space, except for the JVM and
Lean, which reserve more than they use and get a limit of their own. A solver writes files of at most 4 GiB, and Logos
reads at most 64 MiB of each output stream.

## Environment variables

| Variable | Meaning |
| --- | --- |
| `LOGOS_TOOLCHAIN` | where the solvers are |
| `LOGOS_SANDBOX=rlimit` | do not use Bubblewrap |
| `LOGOS_ROOT` | the directory that holds `models/` |
