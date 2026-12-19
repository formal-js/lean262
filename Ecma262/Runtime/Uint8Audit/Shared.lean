module

public import Ecma262.Runtime.Uint8Audit.Read
public import Ecma262.Runtime.DataBlocks.Local

@[expose] public section

namespace Ecma262.Runtime.Uint8Audit
open Memory Uint8 DataBlocks
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h mid : Heap} {o buf : ObjectId} {c backing : Cell}
  {view : TypedArraySlots} {b : BufferSlots} {xs : Bytes} {id i cap j : Nat}

def readEvent (id j : Nat) (x : Octet) : MemoryEntry := ⟨.read ⟨id,j,1⟩ false true,[x]⟩
def writeEvent (id j : Nat) (x : Octet) : MemoryEntry := ⟨.write ⟨id,j,1⟩ .unordered true [x],[]⟩

theorem shared_read (found : h.objects buf = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.shared id cap)) (ok : j + 1 ≤ cap) (x : Octet) :
    Runs δ h (getValueFromBuffer buf j .u8 true .unordered)
      (emit h [readEvent id j x]) (.ok (.number (.ofInt x.val))) := by
  unfold getValueFromBuffer
  apply Runs.bind_normal (ViewConstructors.hasSlots found slot)
  rw [data]
  refine .step .resolve ?_
  simp only [Program.bind,getRawBytesFromSharedBlock,Bind.bind,Program.bind_assoc]
  change Runs _ _ (Program.bind
    (do if j + 1 > cap then return ← required none : Program Unit) _) _ _
  rw [ite_eq_right (Nat.not_lt.mpr ok)]
  refine .step (.recordRead (chosen := [x]) rfl) (.step .agent ?_)
  change Runs _ _ (decodeElement .u8 [x] _) _ _
  rw [decodeByte]
  exact .done

theorem shared_write (found : h.objects buf = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.shared id cap)) (ok : j + 1 ≤ cap) (x : Octet) :
    Runs δ h (setValueInBuffer buf j .u8 (.number (.ofInt x.val)) true .unordered)
      (emit h [writeEvent id j x]) (.ok ()) := by
  unfold setValueInBuffer
  apply Runs.bind_normal (ViewConstructors.hasSlots found slot)
  rw [data]
  refine .step .resolve ?_
  simp only [Program.bind]
  change Runs _ _ (Program.bind
    (do if j + 1 > cap then return ← required none : Program Unit) _) _ _
  rw [ite_eq_right (Nat.not_lt.mpr ok)]
  refine .step .agent ?_
  simp only [Program.bind,Bind.bind,Option.getD_none,encodeByte]
  exact .step (.recordWrite rfl) .done

def events (op : Nat → Nat → Octet → MemoryEntry) (id start : Nat) : Bytes → List MemoryEntry
  | [] => []
  | x :: xs => op id start x :: events op id (start+1) xs

theorem shared_writes (found : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.shared id cap)) (ok : view.byteOffset + i + xs.length ≤ cap) :
    Runs δ h (writes view i xs) (emit h (events writeEvent id (view.byteOffset+i) xs))
      (.ok ()) := by
  induction xs generalizing i h with
  | nil => rw [events,emit_nil]; exact .done
  | cons x xs ih =>
    simp only [List.length_cons] at ok
    rw [writes_cons]
    apply Runs.bind_normal (shared_write found slot data (j := view.byteOffset+i) (by omega) x)
    have rest := ih (h := emit h [writeEvent id (view.byteOffset+i) x])
      (i := i+1) found (by omega)
    rw [emit_add,← Nat.add_assoc] at rest
    exact rest

theorem shared_set (object : h.objects o = some c) (typed : c.typedArray = some view)
    (found : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.shared id cap)) (ok : view.byteOffset + xs.length ≤ cap) :
    Runs δ h (setUint8ArrayBytes o xs) (emit h (events writeEvent id view.byteOffset xs))
      (.ok ()) :=
  Runs.bind_normal (k := fun v => writes v 0 xs) (typedSlots object typed)
    (shared_writes (i := 0) found slot data ok)

/-- Each read records a separate unordered, no-tear event. These are
candidate executions, subject to the shared-memory model's validity rules. -/
theorem shared_reads (found : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.shared id cap)) (ok : view.byteOffset + i + xs.length ≤ cap)
    (rev : Bytes) :
    Runs δ h (reads view i xs.length rev) (emit h (events readEvent id (view.byteOffset+i) xs))
      (.ok (rev.reverse ++ xs)) := by
  induction xs generalizing i h rev with
  | nil => rw [events,emit_nil,List.append_nil]; exact .done
  | cons x xs ih =>
    simp only [List.length_cons] at ok
    apply reads_cons (shared_read found slot data (j := view.byteOffset+i) (by omega) x)
    have rest := ih (h := emit h [readEvent id (view.byteOffset+i) x])
      (i := i+1) found (by omega) (x :: rev)
    rw [emit_add,← Nat.add_assoc] at rest
    simpa only [events,List.singleton_append,List.reverse_cons,List.append_assoc]
      using rest

theorem shared_get (check : Runs δ h (validateTypedArrayBounds o .sc) mid (.ok w))
    (found : mid.objects w.view.buffer = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.shared id cap)) (ok : w.view.byteOffset + xs.length ≤ cap)
    (length : xs.length = w.length) :
    Runs δ h (getUint8ArrayBytes o) (emit mid (events readEvent id w.view.byteOffset xs))
      (.ok xs) := by
  rw [get_bytes]
  apply Runs.bind_normal check
  rw [← length]
  exact shared_reads (i := 0) found slot data ok []

end Ecma262.Runtime.Uint8Audit
