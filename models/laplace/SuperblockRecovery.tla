------------------------ MODULE SuperblockRecovery ------------------------
(* Laplace: the checkpoint store (kernel/snapshot_store.c). Two slots, and one
   superblock that names the active one. A checkpoint goes to the inactive slot
   (records, then header); writing the superblock is the commit point.
   The drive has a write cache: it may put cached sectors on the platter in any
   order, and a power cut loses the rest. A sector is written whole or not. *)
EXTENDS Integers

CONSTANTS
  \* @type: Int;
  MaxEpoch,
  \* @type: Bool;
  Barrier          \* the cache is flushed between the slot and the superblock

Sectors == {"super", "header0", "data0", "header1", "data1"}
None == [epoch |-> 0, slot |-> 0]

VARIABLES
  \* @type: Str -> {epoch: Int, slot: Int};
  disk,
  \* @type: Str -> {epoch: Int, slot: Int};
  cache,           \* None: nothing pending for this sector
  \* @type: Str;
  pc,
  \* @type: Int;
  epoch,           \* of the newest checkpoint that was begun
  \* @type: Int;
  slot,            \* being written
  \* @type: Int;
  durable          \* newest checkpoint known to be on the platter

vars == <<disk, cache, pc, epoch, slot, durable>>

\* @type: (Int) => Str;
Header(s) == IF s = 0 THEN "header0" ELSE "header1"
\* @type: (Int) => Str;
Data(s) == IF s = 0 THEN "data0" ELSE "data1"
Seen(sector) == IF cache[sector] # None THEN cache[sector] ELSE disk[sector]
Flushed == [s \in Sectors |-> Seen(s)]
Empty == [s \in Sectors |-> None]

\* snapshot_store_load: the superblock, the header and the CRC of the records have to agree.
Load ==
  LET sb == disk["super"] IN
  IF sb # None /\ disk[Header(sb.slot)].epoch = sb.epoch /\ disk[Data(sb.slot)].epoch = sb.epoch
  THEN sb.epoch ELSE 0

Init ==
  /\ disk = Empty /\ cache = Empty
  /\ pc = "idle" /\ epoch = 0 /\ slot = 0 /\ durable = 0

Put(sector) == cache' = [cache EXCEPT ![sector] = [epoch |-> epoch, slot |-> slot]]

Begin ==
  /\ pc = "idle" /\ epoch < MaxEpoch
  /\ epoch' = epoch + 1
  /\ slot' = IF Seen("super") = None THEN 0 ELSE 1 - Seen("super").slot
  /\ pc' = "data"
  /\ UNCHANGED <<disk, cache, durable>>

WriteData ==
  /\ pc = "data" /\ Put(Data(slot)) /\ pc' = "header"
  /\ UNCHANGED <<disk, epoch, slot, durable>>

WriteHeader ==
  /\ pc = "header" /\ Put(Header(slot)) /\ pc' = "barrier"
  /\ UNCHANGED <<disk, epoch, slot, durable>>

FlushSlot ==
  /\ pc = "barrier" /\ pc' = "super"
  /\ IF Barrier THEN disk' = Flushed /\ cache' = Empty ELSE UNCHANGED <<disk, cache>>
  /\ UNCHANGED <<epoch, slot, durable>>

WriteSuper ==
  /\ pc = "super" /\ Put("super") /\ pc' = "quiesce"
  /\ UNCHANGED <<disk, epoch, slot, durable>>

\* checkpoint_disk_quiesce: the caller reaches a durable boundary.
Quiesce ==
  /\ pc = "quiesce" /\ pc' = "idle"
  /\ disk' = Flushed /\ cache' = Empty /\ durable' = epoch
  /\ UNCHANGED <<epoch, slot>>

\* The drive writes one cached sector whenever it likes.
Evict ==
  \E s \in Sectors :
    /\ cache[s] # None
    /\ disk' = [disk EXCEPT ![s] = cache[s]]
    /\ cache' = [cache EXCEPT ![s] = None]
    /\ UNCHANGED <<pc, epoch, slot, durable>>

PowerCut ==
  /\ pc # "off" /\ pc' = "off" /\ cache' = Empty
  /\ UNCHANGED <<disk, epoch, slot, durable>>

Reboot ==
  /\ pc = "off" /\ pc' = "idle" /\ durable' = Load
  /\ UNCHANGED <<disk, cache, epoch, slot>>

Next ==
  \/ Begin \/ WriteData \/ WriteHeader \/ FlushSlot \/ WriteSuper \/ Quiesce
  \/ Evict \/ PowerCut \/ Reboot

---------------------------------------------------------------------------
\* After a power cut the store holds the last durable checkpoint, or a newer one.
CheckpointSurvives == pc = "off" => Load >= durable
\* What is loaded was written by one checkpoint, never a mix.
NeverMixed == pc = "off" /\ Load # 0 => Load <= epoch
=============================================================================
