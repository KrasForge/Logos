-------------------------- MODULE WapAtomicCommit --------------------------
(* Metron: write, audit, publish (metron/refinery.py, catalog.py). One builder
   at a time holds the lock of an asset. A snapshot is complete on disk and
   audited before one database transaction moves the pointer; the manifest for
   other programs is written after it. The process can die at any point. *)
EXTENDS Integers, Sequences

CONSTANTS
  \* @type: Int;
  Snapshots,       \* builds 1..Snapshots
  \* @type: Int;
  Rows,            \* rows that come in, per build
  \* @type: Bool;
  Gated,           \* FALSE: sabotage, the pointer moves before the audit
  \* @type: Bool;
  Counted          \* FALSE: sabotage, a rejected row can vanish without a record

VARIABLES
  \* @type: Int;
  builder,         \* the build that holds the lock, 0 for none
  \* @type: Int;
  started,         \* builds started so far
  \* @type: Int -> Str;
  file,            \* absent, partial, complete
  \* @type: Int -> Str;
  audit,           \* none, passed, refused
  \* @type: Int -> Int;
  good,
  \* @type: Int -> Int;
  bad,
  \* @type: Seq(Int);
  history,         \* the database: the last one is current
  \* @type: Bool;
  exported,        \* the database's note that the manifest is up to date
  \* @type: Int;
  manifest         \* the snapshot named in current_manifest.json, 0 for no file

vars == <<builder, started, file, audit, good, bad, history, exported, manifest>>
Builds == 1..Snapshots
Head0 == IF history = <<>> THEN 0 ELSE history[Len(history)]

Init ==
  /\ builder = 0 /\ started = 0
  /\ file = [s \in Builds |-> "absent"]
  /\ audit = [s \in Builds |-> "none"]
  /\ good = [s \in Builds |-> 0]
  /\ bad = [s \in Builds |-> 0]
  /\ history = <<>> /\ exported = TRUE /\ manifest = 0

Start ==
  /\ builder = 0 /\ started < Snapshots
  /\ started' = started + 1 /\ builder' = started + 1
  /\ UNCHANGED <<file, audit, good, bad, history, exported, manifest>>

Write ==
  /\ builder # 0 /\ file[builder] = "absent"
  /\ file' = [file EXCEPT ![builder] = "partial"]
  /\ UNCHANGED <<builder, started, audit, good, bad, history, exported, manifest>>

\* fsync of data, receipt and directory (Catalog._sync)
Complete ==
  /\ builder # 0 /\ file[builder] = "partial"
  /\ file' = [file EXCEPT ![builder] = "complete"]
  /\ UNCHANGED <<builder, started, audit, good, bad, history, exported, manifest>>

\* Each row is kept or set aside; without a good row the build is refused.
Audit ==
  /\ builder # 0 /\ file[builder] = "complete" /\ audit[builder] = "none"
  /\ \E g \in 0..Rows, b \in 0..Rows :
       /\ IF Counted THEN g + b = Rows ELSE g + b <= Rows
       /\ good' = [good EXCEPT ![builder] = g]
       /\ bad' = [bad EXCEPT ![builder] = b]
       /\ audit' = [audit EXCEPT ![builder] = IF g > 0 THEN "passed" ELSE "refused"]
  /\ UNCHANGED <<builder, started, file, history, exported, manifest>>

Refuse ==
  /\ builder # 0 /\ audit[builder] = "refused"
  /\ builder' = 0
  /\ UNCHANGED <<started, file, audit, good, bad, history, exported, manifest>>

\* One transaction: the new row of history, and the manifest becomes stale.
Publish ==
  /\ builder # 0 /\ file[builder] # "absent"
  /\ Gated => file[builder] = "complete" /\ audit[builder] = "passed"
  /\ history' = Append(history, builder)
  /\ exported' = FALSE
  /\ builder' = 0
  /\ UNCHANGED <<started, file, audit, good, bad, manifest>>

\* By the publisher itself, or by whoever uses the catalog next (Catalog._settle).
Export ==
  /\ ~exported
  /\ manifest' = Head0
  /\ exported' = TRUE
  /\ UNCHANGED <<builder, started, file, audit, good, bad, history>>

\* The lock ends with the process; its files stay as they are.
Die ==
  /\ builder # 0
  /\ builder' = 0
  /\ UNCHANGED <<started, file, audit, good, bad, history, exported, manifest>>

Finished == started = Snapshots /\ builder = 0 /\ exported /\ UNCHANGED vars

Next == Start \/ Write \/ Complete \/ Audit \/ Refuse \/ Publish \/ Export \/ Die \/ Finished
Spec == Init /\ [][Next]_vars /\ WF_vars(Export)

---------------------------------------------------------------------------
Published == {history[i] : i \in DOMAIN history}
\* METRON-INV-01: whatever a reader is pointed to is complete and has passed its audit.
ReadersSeeAudited == \A s \in Published : file[s] = "complete" /\ audit[s] = "passed"
ManifestIsPublished == manifest = 0 \/ manifest \in Published
ExportedIsCurrent == exported => manifest = Head0
\* METRON-INV-02: every row that came in is published or set aside.
RowsConserved == \A s \in Builds : audit[s] # "none" => good[s] + bad[s] = Rows
\* A crash between the transaction and the manifest is repaired.
ManifestCatchesUp == ~exported ~> exported
=============================================================================
