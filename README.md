# Logos

Logos proves rules of the KrasForge systems, or finds the shortest way to break them. It runs model checkers, SMT, Lean,
Datalog and optimization behind one set of contracts, and every answer is a receipt that names what was proven, with which
solver, and about which files. When those files change, the proof is **stale** until somebody looks at it again.

| Question | Engine | Command |
|---|---|---|
| Can a protocol reach a bad state? | TLC, Apalache, or the built-in explorer for JSON models | `logos check FILE.tla`, `logos check FILE.json` |
| Does a policy let something through? | Z3, on SMT-LIB or on the real files of a repository | `logos check FILE.smt2`, `logos check models/oikos/edge.py --upstream Oikos=../Oikos` |
| Is a theorem really proven? | Lean 4, checked again by its independent checker | `logos check FILE.lean` |
| Do Datalog rules still derive what they should? | built-in engine against Soufflé | `logos check-datalog FILE.json` |
| What is the smallest cut, the best portfolio, the frontier? | exact search and Clingo | `logos solve-opt FILE.json` |
| Do the proofs still speak about the code? | digests in `models/bindings.json` | `logos drift --upstream Praxis=../Praxis` |

Exit codes: 0 holds, 1 refuted, 2 stale, 3 unknown. Unknown is never a pass.

## Statuses

| Status | Meaning |
|---|---|
| `PROVEN_UNBOUNDED` | Proven for every case (Z3 without bounds, Lean) |
| `VERIFIED_BOUNDED` | Every case within the bounds that the receipt lists |
| `REFUTED` | There is a counterexample, and the receipt has it |
| `UNKNOWN_OR_TIMEOUT` | No answer; the error says why |

A model without reachable behaviour, assumptions that contradict each other, a Lean proof with `sorry` or an axiom of its
own, and a Datalog rule that derives nothing are errors, not proofs.

## The proofs here

| Proof | About | Result |
|---|---|---|
| `GenerationFencing` | Praxis: a worker that lost its lease commits nothing | holds |
| `ChildDelegation` | Praxis: a child process never gets more authority than its parent | proven in Lean |
| `WapAtomicCommit` | Metron: readers see a whole snapshot or the previous one | holds |
| `dark_mesh`, `edge` | Oikos: who reaches which port; what the edge policy lets through | proven for all packets; paths up to 8 segments |
| `tenant_scoping` | Modulo: queries stay inside the tenant | proven |
| `SuperblockRecovery` | Laplace: a checkpoint survives a power cut | **refuted** for the code as it is |

`SuperblockRecovery` is refuted on purpose: if the drive reorders writes and power fails, the superblock can point at data
that never arrived. `models/laplace/replay` repeats the schedule against Laplace's own `snapshot_store.c`.
`SuperblockRecovery.design.cfg` is the same model with a flush before the superblock, and holds. Laplace's #281 adds that
flush (`ab_store_barrier`); once it is on Laplace's main, adapt the model to its two superblock copies, set `Barrier` to TRUE
and rebind.

`tests/sabotage` breaks each model one rule at a time and expects the matching statement to fail.

## Counterexamples

`logos trace RECEIPT --to text|pytest|laplace|audit-core` turns one into a readable story, a Praxis test, a fault schedule
(`fault-transcript-v1`, a format of this repository until Laplace has its own) or an audit-core artefact.

## Server

`logos serve` speaks MCP over stdio. `logos serve --http` listens on :8300 with mutual TLS and bearer tokens (without TLS on
loopback only) and offers `run_model_check`, `run_z3_check`, `run_lean_proof`, `verify_datalog_equivalence`,
`solve_cutset_or_frontier`, `check_contract_drift` and `read_result`. An answer above 2 KiB is put aside: the reply has its
digest and what matters most, and `read_result` gives the rest in pages.

A caller sends digests, never files, to `check_contract_drift`. Praxis uses that as the validator `logos-proof`.

## Setup

    mise install && mise run setup    # Python packages, and solvers pinned by digest in toolchain.lock.json (about 3.5 GB)
    mise run check                    # lint, types, every test
    scripts/offline.sh                # the image: all models and sabotage tests with --network=none in less than 90 s

Solvers run in Bubblewrap: no network, no home directory, limits on time and memory. Where user namespaces are not
available only the limits remain, the receipt says `rlimit`, and Lean text from a client is refused.

After a bound file changed: read the change, adapt the model if needed, then `logos drift --rebind --upstream NAME=DIR`. The
policy models are also tested on copies in `tests/fixtures/upstream`; refresh those with the same commit.

## Limits

- There is no mathlib. The Lean proof needs only Lean's own library, and mathlib would add several gigabytes to the image.
- TLC is 1.7.4, the last stable release.
- A model is a description of code. The digests show that the code is the one that was described, not that the description
  is right. The replays against the real Praxis and Laplace code are there for that.
