module

public import Ecma262.Runtime.TypedSet.Snapshot

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedSet
open ReferenceRecords Memory
open DataBlocks (emit)
open Uint8Audit (update readByte writeByte shared_read shared_write readEvent writeEvent events)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {δ : Dispatch} {h f : Heap} {src dst : ObjectId} {a b i : Nat}
    {sc dc : Cell} {s d : BufferSlots} {allBytes xs suffix before old rest : Bytes}
    {id cap : Nat}

private theorem advance {x : Fin 256}
    (tail : allBytes.drop (a+i) = (x::xs) ++ suffix) :
    allBytes.drop (a+(i+1)) = xs ++ suffix := by
  rw [←Nat.add_assoc,←List.drop_drop,tail]
  rfl

theorem byte_step {x : Fin 256} {mid : Heap}
    (load : Runs δ h (getValueFromBuffer src (a+i) .u8 true .unordered)
      mid (.ok (.number (.ofInt x.val))))
    (save : Runs δ mid (setValueInBuffer dst (b+i) .u8 (.number (.ofInt x.val)) true .unordered)
      f (.ok ())) :
    move δ src dst a b .u8 .u8 i h f (.ok ()) := by
  rw [move_ok]
  simp only [Buffer.Element.size,Nat.mul_one]
  exact ⟨_,_,load,save⟩

/-- Exact bytewise local result, including the frame. This works also
when src is the newly allocated snapshot of the old destination. -/
theorem local_bytes (different : src ≠ dst)
    (source : h.objects src = some sc) (sSlot : sc.buffer = some s)
    (sData : s.data = some (.localBytes allBytes))
    (window : allBytes.drop (a+i) = xs ++ suffix)
    (target : h.objects dst = some dc) (dSlot : dc.buffer = some d)
    (dData : d.data = some (.localBytes (before ++ old ++ rest)))
    (len : old.length = xs.length) (pos : before.length = b+i) :
    ∃ final, actions (move δ src dst a b .u8 .u8) i xs.length h final (.ok ()) ∧
      final.objects dst = some (Uint8Audit.update dc d (before ++ xs ++ rest)) ∧
      (∀ j, j ≠ dst → final.objects j = h.objects j) ∧
      final.memoryEvents = h.memoryEvents := by
  induction xs generalizing h dc d before old i with
  | nil =>
    have empty := List.eq_nil_of_length_eq_zero len
    subst old
    have unchanged : Uint8Audit.update dc d (before ++ [] ++ rest) = dc := by
      unfold Uint8Audit.update
      rw [← dData]
      change {dc with buffer := some d} = dc
      rw [← dSlot]
    exact ⟨h,⟨rfl,rfl⟩,by rw [unchanged];exact target,fun _ _ => rfl,rfl⟩
  | cons x xs ih =>
    cases old with
    | nil => simp at len
    | cons y ys =>
      have ok : b + i + 1 ≤ (before ++ (y::ys) ++ rest).length := by
        simp only [List.length_append,List.length_cons]; omega
      have head := writeByte (δ := δ) target dSlot dData ok x
      have changeBytes : replaceBytes (before ++ (y::ys) ++ rest) (b+i) [x] =
          before ++ [x] ++ ys ++ rest := by
        rw [←pos]
        simp only [List.append_assoc,List.cons_append,List.nil_append,Uint8Audit.single]
      rw [changeBytes] at head
      let cell := Uint8Audit.update dc d (before ++ [x] ++ ys ++ rest)
      let mid := h.set dst cell
      have main : mid.objects dst = some cell := Heap.get_set ..
      have unchanged : mid.objects src = some sc :=
        (Heap.get_other _ _ _ _ different).trans source
      obtain ⟨final,tail,stored,frame,same⟩ := ih (i := i+1) (old := ys) (before := before ++ [x])
        unchanged (advance window) main
        (d := {d with data := some (.localBytes (before ++ [x] ++ ys ++ rest))})
        rfl rfl (Nat.succ.inj len) (by simp;omega)
      have get := readByte (δ := δ) (x := x) (rest := xs ++ suffix) source sSlot sData window
      refine ⟨final,.inl ⟨_,(),byte_step get head,tail⟩,?_,
        fun j ne => (frame j ne).trans (Heap.get_other _ _ _ _ ne),same⟩
      simpa only [cell,Uint8Audit.update,List.append_assoc,List.cons_append,List.nil_append] using stored

/-- Local snapshot to shared destination: reads of the temporary
buffer emit no further events. Exactly one write per byte follows. -/
theorem snapshot_writes
    (source : h.objects src = some sc) (sSlot : sc.buffer = some s)
    (sData : s.data = some (.localBytes allBytes))
    (window : allBytes.drop (a+i) = xs ++ suffix)
    (target : h.objects dst = some dc) (dSlot : dc.buffer = some d)
    (dData : d.data = some (.shared id cap))
    (fits : b+i+xs.length ≤ cap) :
    actions (move δ src dst a b .u8 .u8) i xs.length h
      (emit h (events writeEvent id (b+i) xs)) (.ok ()) := by
  induction xs generalizing h i with
  | nil => rw [events,DataBlocks.emit_nil]; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at fits
    have get := readByte (δ := δ) (x := x) (rest := xs ++ suffix) source sSlot sData window
    have save := shared_write (δ := δ) (j := b+i) target dSlot dData (by omega) x
    rw [List.length_cons,events,←List.singleton_append,←DataBlocks.emit_add]
    refine .inl ⟨_,(),byte_step get save,?_⟩
    rw [Nat.add_assoc b i 1]
    exact ih source (advance window) target (by omega)

/-- Disjoint shared blocks interleave read and write events. These
remain candidate executions, subject to shared-memory validity. -/
def pairs (reader writer a b : Nat) : Bytes → List MemoryEntry
  | [] => []
  | x :: xs => readEvent reader a x :: writeEvent writer b x :: pairs reader writer (a+1) (b+1) xs

theorem shared_bytes {reader writer inCap outCap : Nat}
    (source : h.objects src = some sc) (sSlot : sc.buffer = some s)
    (sData : s.data = some (.shared reader inCap))
    (target : h.objects dst = some dc) (dSlot : dc.buffer = some d)
    (dData : d.data = some (.shared writer outCap))
    (input : a+i+xs.length ≤ inCap) (output : b+i+xs.length ≤ outCap) :
    actions (move δ src dst a b .u8 .u8) i xs.length h
      (emit h (pairs reader writer (a+i) (b+i) xs)) (.ok ()) := by
  induction xs generalizing h i with
  | nil => rw [pairs,DataBlocks.emit_nil]; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at input output
    have get := shared_read (δ := δ) (j := a+i) source sSlot sData (by omega) x
    have save := shared_write (δ := δ) (j := b+i) (h := emit h [readEvent reader (a+i) x])
      target dSlot dData (by omega) x
    rw [List.length_cons,pairs,←List.singleton_append,←DataBlocks.emit_add,
      ←List.singleton_append (x := writeEvent writer (b+i) x),←DataBlocks.emit_add]
    refine .inl ⟨_,(),byte_step get save,?_⟩
    rw [Nat.add_assoc b i 1,Nat.add_assoc a i 1]
    exact ih (i := i+1) (h := emit (emit h [readEvent reader (a+i) x]) [writeEvent writer (b+i) x]) source target (by omega) (by omega)

end Ecma262.Runtime.TypedSet
