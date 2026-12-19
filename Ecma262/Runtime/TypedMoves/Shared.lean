module

public import Ecma262.Runtime.TypedMoves.Bounds

@[expose] public section

namespace Ecma262.Runtime.TypedMoves
open Memory ReferenceRecords ArrayMoves DataBlocks
open Uint8Audit (readEvent writeEvent shared_read shared_write)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Each octet is the byte returned by that iteration's unordered
shared read, in iteration order (descending when ranges overlap on
the right). No simultaneous snapshot of the source is assumed. -/
def events (id src dst count : Nat) (i : Nat) : Bytes → List MemoryEntry
  | [] => []
  | x :: rest =>
    let k := offset src dst count i
    readEvent id (src+k) x :: writeEvent id (dst+k) x :: events id src dst count (i+1) rest

variable {δ : Dispatch} {h : Heap} {buf : ObjectId} {backing : Cell} {b : BufferSlots}
  {id cap src dst count i : Nat} {reads : Bytes}

theorem events_length :
    (events id src dst count i reads).length = 2 * reads.length := by
  induction reads generalizing i with
  | nil => rfl
  | cons x rest ih => simp only [events,List.length_cons,ih]; omega

theorem shared_walk (found : h.objects buf = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.shared id cap)) (left : src + count ≤ cap)
    (right : dst + count ≤ cap) (finish : i + reads.length = count) :
    Prefix (byteAt δ buf buf src dst count (backward src dst count)) i reads.length h
      (emit h (events id src dst count i reads)) := by
  induction reads generalizing i h with
  | nil => rw [events,emit_nil]; exact .nil
  | cons x rest ih =>
    rw [List.length_cons] at finish
    let k := offset src dst count i
    have bound : k < count := (offset_range (by omega : i < count)).1
    let mid := emit h [readEvent id (src+k) x]
    let after := emit mid [writeEvent id (dst+k) x]
    have step : byteAt δ buf buf src dst count (backward src dst count) i h after (.ok ()) :=
      .inl ⟨_,_,shared_read (δ := δ) found slot data (j := src+k) (by omega) x,
        shared_write (δ := δ) (h := mid) found slot data (j := dst+k) (by omega) x⟩
    refine .cons step ?_
    have rem := ih (i := i+1) (h := after) found (by omega)
    unfold after mid at rem
    rw [emit_add (emit h _),emit_add h _ (_ ++ _)] at rem
    exact rem

/-- One candidate trace per chosen byte stream. This is a statement
about event generation. The memory model separately decides consistency
with reads-from, happens-before and synchronization constraints. -/
theorem shared_copy (found : h.objects buf = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.shared id cap))
    (left : src + reads.length ≤ cap) (right : dst + reads.length ≤ cap) :
    Runs δ h (TypedFn.copyBytes buf buf src dst reads.length (backward src dst reads.length))
      (emit h (events id src dst reads.length 0 reads)) (.ok ()) := by
  change run δ _ _ _ _
  rw [copy_bytes,walk_ok]
  exact shared_walk found slot data left right (Nat.zero_add _)

end Ecma262.Runtime.TypedMoves
