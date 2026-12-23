------------------------- MODULE GenerationFencing -------------------------
(* Praxis: a task that is moved to another worker, and the effect ledger.
   A worker that was declared lost may still be running (a zombie) and deliver
   its result late. praxis/remote (workers, placement, recovery) gives every
   placement a generation; only a result of the current one is taken over.
   The effect of a committed task is applied by a host that can crash between
   the call to the outside and its receipt (praxis/kernel/effect_service.py). *)
EXTENDS Integers, Sequences

CONSTANTS
  \* @type: Set(Str);
  Workers,
  \* @type: Int;
  MaxGeneration,
  \* @type: Bool;
  Fenced,          \* FALSE: sabotage, results are taken without looking at the generation
  \* @type: Bool;
  Reconciled       \* FALSE: sabotage, after a crash the effect is simply tried again

VARIABLES
  \* @type: Int;
  generation,      \* of the newest placement
  \* @type: Str;
  holder,          \* the worker the host believes in, or "none"
  \* @type: Str -> Int;
  running,         \* the generation each worker is working for, 0 when idle
  \* @type: Set({worker: Str, gen: Int});
  results,         \* delivered, not yet looked at
  \* @type: Seq({gen: Int, current: Int});
  commits,         \* what was taken over, and what was current at that time
  \* @type: Str;
  effect,
  \* @type: Int;
  outside          \* how often the outside world saw the effect

vars == <<generation, holder, running, results, commits, effect, outside>>

Init ==
  /\ generation = 0
  /\ holder = "none"
  /\ running = [w \in Workers |-> 0]
  /\ results = {}
  /\ commits = <<>>
  /\ effect = "none"
  /\ outside = 0

Place(w) ==
  /\ holder = "none" /\ commits = <<>> /\ generation < MaxGeneration /\ running[w] = 0
  /\ generation' = generation + 1
  /\ holder' = w
  /\ running' = [running EXCEPT ![w] = generation + 1]
  /\ UNCHANGED <<results, commits, effect, outside>>

\* Heartbeats stay away. The host stops believing in the worker, which goes on.
DeclareLost ==
  /\ holder # "none"
  /\ holder' = "none"
  /\ UNCHANGED <<generation, running, results, commits, effect, outside>>

Deliver(w) ==
  /\ running[w] # 0
  /\ results' = results \union {[worker |-> w, gen |-> running[w]]}
  /\ running' = [running EXCEPT ![w] = 0]
  /\ UNCHANGED <<generation, holder, commits, effect, outside>>

\* @type: ({worker: Str, gen: Int}) => Bool;
IsCurrent(r) == r.gen = generation /\ r.worker = holder

Commit ==
  \E r \in results :
    /\ Fenced => IsCurrent(r)
    /\ Len(commits) < 2
    /\ results' = results \ {r}
    /\ commits' = Append(commits, [gen |-> r.gen, current |-> generation])
    /\ holder' = IF r.worker = holder THEN "none" ELSE holder
    /\ effect' = IF effect = "none" THEN "staged" ELSE effect
    /\ UNCHANGED <<generation, running, outside>>

Discard ==
  \E r \in results :
    /\ ~IsCurrent(r)
    /\ results' = results \ {r}
    /\ UNCHANGED <<generation, holder, running, commits, effect, outside>>

BeginApply ==
  /\ effect = "staged" /\ effect' = "applying"
  /\ UNCHANGED <<generation, holder, running, results, commits, outside>>

CallOutside ==
  /\ effect = "applying" /\ effect' = "called" /\ outside' = outside + 1
  /\ UNCHANGED <<generation, holder, running, results, commits>>

RecordReceipt ==
  /\ effect = "called" /\ effect' = "applied"
  /\ UNCHANGED <<generation, holder, running, results, commits, outside>>

\* The ledger says "applying" in both cases; the host no longer knows whether it called.
Crash ==
  /\ effect \in {"applying", "called"} /\ outside < 2
  /\ effect' = "unknown"
  /\ UNCHANGED <<generation, holder, running, results, commits, outside>>

\* Ask the outside for the idempotency key before anything is tried again.
Reconcile ==
  /\ effect = "unknown"
  /\ effect' = IF Reconciled /\ outside > 0 THEN "applied" ELSE "staged"
  /\ UNCHANGED <<generation, holder, running, results, commits, outside>>

\* Nothing is left to do: the effect is applied, or every placement was lost.
Finished ==
  /\ results = {} /\ holder = "none" /\ \A w \in Workers : running[w] = 0
  /\ effect = "applied" \/ (commits = <<>> /\ generation = MaxGeneration)
  /\ UNCHANGED vars

Next ==
  \/ \E w \in Workers : Place(w)
  \/ DeclareLost
  \/ \E w \in Workers : Deliver(w)
  \/ Commit \/ Discard
  \/ BeginApply \/ CallOutside \/ RecordReceipt \/ Crash \/ Reconcile
  \/ Finished

---------------------------------------------------------------------------
\* PRAXIS-INV-02: no result of a fenced generation is ever taken over.
NoZombieCommit == \A i \in DOMAIN commits : commits[i].gen = commits[i].current
AtMostOneCommit == Len(commits) <= 1
\* PRAXIS-INV-04: the outside sees an effect at most once, whenever the host crashes.
EffectAtMostOnce == outside <= 1
AppliedMeansSeen == effect = "applied" => outside = 1
=============================================================================
