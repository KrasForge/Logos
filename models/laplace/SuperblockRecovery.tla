------------------------ MODULE SuperblockRecovery ------------------------
(* Laplace: the checkpoint store (kernel/snapshot_store.c, include/ab_superblock.h).
   Two slots, and a superblock that names the active one, in two copies. A
   checkpoint goes to the inactive slot (records, then header); writing the
   superblock copy that is not current is the commit point. Clearing the store is
   a commit too, of a superblock that names no slot.
   The drive has a write cache: it may put cached sectors on the platter in any
   order, and a power cut loses the rest. It may also cut a superblock in the
   middle; its CRC then fails, which counts as nothing written.
   Assumed, not proven: a flush that returned has emptied the drive's cache. *)
EXTENDS Integers

CONSTANTS
  \* @type: Int;
  MaxEpoch,
  \* @type: Bool;
  Barrier,         \* FALSE: sabotage, the cache is not flushed between the slot and the superblock
  \* @type: Bool;
  TwoCopies,       \* FALSE: sabotage, the superblock is written in place
  \* @type: Bool;
  ClearCommits     \* FALSE: sabotage, clearing only erases the current superblock

Copies == {"superA", "superB"}
Sectors == Copies \union {"header0", "data0", "header1", "data1"}
None == [epoch |-> 0, slot |-> 0]
NoSlot == 2

VARIABLES
  \* @type: Str -> {epoch: Int, slot: Int};
  disk,
  \* @type: Str -> {epoch: Int, slot: Int};
  cache,           \* None: nothing pending for this sector
  \* @type: Str;
  pc,
  \* @type: Int;
  epoch,           \* of the newest commit that was begun, a checkpoint or a clear
  \* @type: Int;
  slot,            \* being written
  \* @type: Int;
  durable,         \* newest checkpoint known to be on the platter, 0 once it may be cleared
  \* @type: Int;
  floor            \* newest commit known to be on the platter

vars == <<disk, cache, pc, epoch, slot, durable, floor>>

\* @type: (Int) => Str;
Header(s) == IF s = 0 THEN "header0" ELSE "header1"
\* @type: (Int) => Str;
Data(s) == IF s = 0 THEN "data0" ELSE "data1"
Seen(sector) == IF cache[sector] # None THEN cache[sector] ELSE disk[sector]
Flushed == [s \in Sectors |-> Seen(s)]
Empty == [s \in Sectors |-> None]

\* ab_load: the valid copy with the highest sequence number. Epochs rise with it.
\* @type: (Str -> {epoch: Int, slot: Int}) => Str;
Current(d) == IF d["superA"].epoch > d["superB"].epoch THEN "superA" ELSE "superB"

\* snapshot_store_load: the superblock, the header and the CRC of the records have to agree. 0: no checkpoint.
Load ==
  LET sb == disk[Current(disk)] IN
  IF sb # None /\ sb.slot # NoSlot /\ disk[Header(sb.slot)].epoch = sb.epoch /\ disk[Data(sb.slot)].epoch = sb.epoch
  THEN sb.epoch ELSE 0

Init ==
  /\ disk = Empty /\ cache = Empty
  /\ pc = "idle" /\ epoch = 0 /\ slot = 0 /\ durable = 0 /\ floor = 0

Put(sector) == cache' = [cache EXCEPT ![sector] = [epoch |-> epoch, slot |-> slot]]

Begin ==
  /\ pc = "idle" /\ epoch < MaxEpoch
  /\ epoch' = epoch + 1
  /\ LET sb == Flushed[Current(Flushed)] IN slot' = IF sb = None \/ sb.slot = NoSlot THEN 0 ELSE 1 - sb.slot
  /\ pc' = "data"
  /\ UNCHANGED <<disk, cache, durable, floor>>

\* snapshot_store_clear: from here on the old checkpoint may be there or not.
Clear ==
  /\ pc = "idle" /\ epoch < MaxEpoch
  /\ epoch' = epoch + 1 /\ slot' = NoSlot /\ durable' = 0
  /\ IF ClearCommits THEN pc' = "barrier" /\ UNCHANGED <<disk, cache, floor>>
     ELSE /\ pc' = "idle" /\ floor' = epoch + 1 /\ cache' = Empty
          /\ disk' = [Flushed EXCEPT ![Current(Flushed)] = None]

WriteData ==
  /\ pc = "data" /\ Put(Data(slot)) /\ pc' = "header"
  /\ UNCHANGED <<disk, epoch, slot, durable, floor>>

WriteHeader ==
  /\ pc = "header" /\ Put(Header(slot)) /\ pc' = "barrier"
  /\ UNCHANGED <<disk, epoch, slot, durable, floor>>

FlushSlot ==
  /\ pc = "barrier" /\ pc' = "super"
  /\ IF Barrier THEN disk' = Flushed /\ cache' = Empty ELSE UNCHANGED <<disk, cache>>
  /\ UNCHANGED <<epoch, slot, durable, floor>>

WriteSuper ==
  /\ pc = "super" /\ pc' = "quiesce"
  /\ Put(IF TwoCopies /\ Current(Flushed) = "superA" THEN "superB" ELSE "superA")
  /\ UNCHANGED <<disk, epoch, slot, durable, floor>>

\* The second flush of ab_commit: the checkpoint is durable when the call returns.
Quiesce ==
  /\ pc = "quiesce" /\ pc' = "idle"
  /\ disk' = Flushed /\ cache' = Empty /\ durable' = (IF slot = NoSlot THEN 0 ELSE epoch) /\ floor' = epoch
  /\ UNCHANGED <<epoch, slot>>

\* The drive writes one cached sector whenever it likes.
Evict ==
  \E s \in Sectors :
    /\ cache[s] # None
    /\ disk' = [disk EXCEPT ![s] = cache[s]]
    /\ cache' = [cache EXCEPT ![s] = None]
    /\ UNCHANGED <<pc, epoch, slot, durable, floor>>

PowerCut ==
  /\ pc # "off" /\ pc' = "off" /\ cache' = Empty
  /\ \/ UNCHANGED disk
     \/ \E s \in Copies : cache[s] # None /\ disk' = [disk EXCEPT ![s] = None]
  /\ UNCHANGED <<epoch, slot, durable, floor>>

Reboot ==
  /\ pc = "off" /\ pc' = "idle" /\ durable' = Load
  /\ LET now == disk[Current(disk)].epoch IN floor' = IF now > floor THEN now ELSE floor
  /\ UNCHANGED <<disk, cache, epoch, slot>>

Next ==
  \/ Begin \/ Clear \/ WriteData \/ WriteHeader \/ FlushSlot \/ WriteSuper \/ Quiesce
  \/ Evict \/ PowerCut \/ Reboot

---------------------------------------------------------------------------
\* After a power cut the store holds the last durable checkpoint, or a newer one.
CheckpointSurvives == pc = "off" => Load >= durable
\* And never one from before it, nor from before a clear.
NeverOlder == pc = "off" /\ Load # 0 => Load >= floor
\* What is loaded was written by one checkpoint, never a mix.
NeverMixed == pc = "off" /\ Load # 0 => Load <= epoch
=============================================================================
