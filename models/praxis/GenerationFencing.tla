------------------------- MODULE GenerationFencing -------------------------
(* Praxis: a task that is moved to another worker, and the effect ledger.
   A worker that was declared lost may still be running (a zombie) and deliver
   its result late. praxis/remote (workers, placement, recovery) gives every
   placement a generation; only a result of the current one is taken over.
   The effect of a committed task is applied by a host that can crash between
   the call to the outside and its receipt (praxis/kernel/effect_service.py).
   An applied effect can be taken back once, and the host can crash there too.
   A worker that fetches its work under a lease (praxis/remote/leases.py,
   praxis/storage/generations.py) takes the same steps: a claim is Place, a lease
   that ran out is DeclareLost, `require` is IsCurrent. *)
EXTENDS Integers, Sequences

CONSTANTS
  \* @type: Set(Str);
  Workers,
  \* @type: Int;
  MaxGeneration,
  \* @type: Bool;
  Fenced,          \* FALSE: sabotage, results are taken without looking at the generation
  \* @type: Bool;
  Reconciled,      \* FALSE: sabotage, after a crash the effect is simply tried again
  \* @type: Bool;
  UndoReconciled   \* FALSE: sabotage, and so is taking it back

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
  outside,         \* how often the outside world saw the effect
  \* @type: Int;
  undone           \* and how often it saw it taken back

vars == <<generation, holder, running, results, commits, effect, outside, undone>>

Init ==
  /\ generation = 0
  /\ holder = "none"
  /\ running = [w \in Workers |-> 0]
  /\ results = {}
  /\ commits = <<>>
  /\ effect = "none"
  /\ outside = 0
  /\ undone = 0

Place(w) ==
  /\ holder = "none" /\ commits = <<>> /\ generation < MaxGeneration /\ running[w] = 0
  /\ generation' = generation + 1
  /\ holder' = w
  /\ running' = [running EXCEPT ![w] = generation + 1]
  /\ UNCHANGED <<results, commits, effect, outside, undone>>

\* Heartbeats stay away. The host stops believing in the worker, which goes on.
DeclareLost ==
  /\ holder # "none"
  /\ holder' = "none"
  /\ UNCHANGED <<generation, running, results, commits, effect, outside, undone>>

Deliver(w) ==
  /\ running[w] # 0
  /\ results' = results \union {[worker |-> w, gen |-> running[w]]}
  /\ running' = [running EXCEPT ![w] = 0]
  /\ UNCHANGED <<generation, holder, commits, effect, outside, undone>>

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
    /\ UNCHANGED <<generation, running, outside, undone>>

Discard ==
  \E r \in results :
    /\ ~IsCurrent(r)
    /\ results' = results \ {r}
    /\ UNCHANGED <<generation, holder, running, commits, effect, outside, undone>>

BeginApply ==
  /\ effect = "staged" /\ effect' = "applying"
  /\ UNCHANGED <<generation, holder, running, results, commits, outside, undone>>

CallOutside ==
  /\ effect = "applying" /\ effect' = "called" /\ outside' = outside + 1
  /\ UNCHANGED <<generation, holder, running, results, commits, undone>>

RecordReceipt ==
  /\ effect = "called" /\ effect' = "applied"
  /\ UNCHANGED <<generation, holder, running, results, commits, outside, undone>>

\* The ledger says "applying" in both cases; the host no longer knows whether it called.
Crash ==
  /\ effect \in {"applying", "called"} /\ outside < 2
  /\ effect' = "unknown"
  /\ UNCHANGED <<generation, holder, running, results, commits, outside, undone>>

\* Ask the outside for the idempotency key before anything is tried again.
Reconcile ==
  /\ effect = "unknown"
  /\ effect' = IF Reconciled /\ outside > 0 THEN "applied" ELSE "staged"
  /\ UNCHANGED <<generation, holder, running, results, commits, outside, undone>>

\* Recorded as "compensating" before the adapter runs.
BeginUndo ==
  /\ effect = "applied" /\ effect' = "compensating"
  /\ UNCHANGED <<generation, holder, running, results, commits, outside, undone>>

UndoOutside ==
  /\ effect = "compensating" /\ effect' = "undone" /\ undone' = undone + 1
  /\ UNCHANGED <<generation, holder, running, results, commits, outside>>

RecordUndo ==
  /\ effect = "undone" /\ effect' = "compensated"
  /\ UNCHANGED <<generation, holder, running, results, commits, outside, undone>>

CrashUndo ==
  /\ effect \in {"compensating", "undone"} /\ undone < 2
  /\ effect' = "undo unknown"
  /\ UNCHANGED <<generation, holder, running, results, commits, outside, undone>>

\* As above: only an outside that says "not taken back" makes the effect applied again.
ReconcileUndo ==
  /\ effect = "undo unknown"
  /\ effect' = IF UndoReconciled /\ undone > 0 THEN "compensated" ELSE "applied"
  /\ UNCHANGED <<generation, holder, running, results, commits, outside, undone>>

\* Nothing is left to do: the effect is applied or taken back, or every placement was lost.
Finished ==
  /\ results = {} /\ holder = "none" /\ \A w \in Workers : running[w] = 0
  /\ effect \in {"applied", "compensated"} \/ (commits = <<>> /\ generation = MaxGeneration)
  /\ UNCHANGED vars

Next ==
  \/ \E w \in Workers : Place(w)
  \/ DeclareLost
  \/ \E w \in Workers : Deliver(w)
  \/ Commit \/ Discard
  \/ BeginApply \/ CallOutside \/ RecordReceipt \/ Crash \/ Reconcile
  \/ BeginUndo \/ UndoOutside \/ RecordUndo \/ CrashUndo \/ ReconcileUndo
  \/ Finished

---------------------------------------------------------------------------
\* PRAXIS-INV-02: no result of a fenced generation is ever taken over.
NoZombieCommit == \A i \in DOMAIN commits : commits[i].gen = commits[i].current
AtMostOneCommit == Len(commits) <= 1
\* PRAXIS-INV-04: the outside sees an effect at most once, whenever the host crashes.
EffectAtMostOnce == outside <= 1
AppliedMeansSeen == effect = "applied" => outside = 1 /\ undone = 0
UndoneAtMostOnce == undone <= 1
CompensatedMeansUndone == effect = "compensated" => outside = 1 /\ undone = 1
=============================================================================
