module

public import Ecma262.Runtime.Uint8Audit.Byte

@[expose] public section

namespace Ecma262.Runtime.Uint8Audit
open Memory Uint8
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h : Heap} {o buf : ObjectId} {c backing : Cell}
  {view : TypedArraySlots} {b : BufferSlots} {xs before old rest : Bytes} {i : Nat}

def writes (view : TypedArraySlots) (i : Nat) (xs : Bytes) : Program Unit := do
  for (byte,j) in xs.zipIdx i do
    setValueInBuffer view.buffer (view.byteOffset + j) .u8 (.number (Number.ofInt byte.val))
      true .unordered

theorem writes_cons (view : TypedArraySlots) (i : Nat) (x : Octet) (xs : Bytes) :
    writes view i (x :: xs) = Program.bind
      (setValueInBuffer view.buffer (view.byteOffset + i) .u8 (.number (.ofInt x.val))
        true .unordered) (fun _ => writes view (i+1) xs) := by
  simp only [writes,List.zipIdx_cons,List.forIn_cons,Bind.bind,Program.bind_assoc]
  rfl

theorem single (a z : Bytes) (x y : Octet) :
    replaceBytes (a ++ y :: z) a.length [x] = a ++ x :: z := by
  simp [replaceBytes,← List.drop_drop]

/-- Exact frame of a local write, including the unchanged portion past the
last complete chunk. The loop is indexed relative to the view, not its buffer. -/
theorem local_writes (found : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.localBytes (before ++ old ++ rest)))
    (len : old.length = xs.length) (pos : before.length = view.byteOffset + i) :
    ∃ final, Runs δ h (writes view i xs) final (.ok ()) ∧
      final.objects view.buffer = some (update backing b (before ++ xs ++ rest)) ∧
      ∀ j, j ≠ view.buffer → final.objects j = h.objects j := by
  induction xs generalizing h backing b before old i with
  | nil =>
    have z := List.eq_nil_of_length_eq_zero len
    subst old
    have idem : update backing b (before ++ [] ++ rest) = backing := by
      unfold update
      rw [← data]
      change {backing with buffer := some b} = backing
      rw [← slot]
    exact ⟨h,.done,by rw [idem]; exact found,fun _ _ => rfl⟩
  | cons x xs ih =>
    cases old with
    | nil => simp at len
    | cons y ys =>
      rw [writes_cons]
      have ok : view.byteOffset + i + 1 ≤ (before ++ (y :: ys) ++ rest).length := by
        simp only [List.length_append,List.length_cons]; omega
      have head := writeByte (δ := δ) found slot data ok x
      have changeBytes : replaceBytes (before ++ (y :: ys) ++ rest) (view.byteOffset+i) [x] =
          before ++ [x] ++ ys ++ rest := by
        rw [← pos]
        simp only [List.append_assoc,List.cons_append,List.nil_append,single]
      rw [changeBytes] at head
      let cell := update backing b (before ++ [x] ++ ys ++ rest)
      let mid := h.set view.buffer cell
      have main : mid.objects view.buffer = some cell := Heap.get_set ..
      obtain ⟨final,tail,stored,frame⟩ := ih (i := i+1) (old := ys) (before := before ++ [x])
        main (b := {b with data := some (.localBytes (before ++ [x] ++ ys ++ rest))})
        rfl rfl (Nat.succ.inj len) (by simp; omega)
      refine ⟨final,Runs.bind_normal head tail,?_,fun j ne => (frame j ne).trans (Heap.get_other _ _ _ _ ne)⟩
      simpa only [cell,update,List.append_assoc,List.cons_append,List.nil_append] using stored

theorem stored (object : h.objects o = some c) (typed : c.typedArray = some view)
    (found : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.localBytes old))
    (fits : view.byteOffset + xs.length ≤ old.length) :
    ∃ final, Runs δ h (setUint8ArrayBytes o xs) final (.ok ()) ∧
      final.objects view.buffer = some (update backing b (replaceBytes old view.byteOffset xs)) ∧
      ∀ j, j ≠ view.buffer → final.objects j = h.objects j := by
  have pieces : old.take view.byteOffset ++ (old.drop view.byteOffset).take xs.length ++
      old.drop (view.byteOffset + xs.length) = old := by
    rw [List.append_assoc,← List.drop_drop,List.take_append_drop,List.take_append_drop]
  obtain ⟨final,run,stored,frame⟩ := local_writes (δ := δ) (xs := xs) (i := 0)
    (before := old.take view.byteOffset) (old := (old.drop view.byteOffset).take xs.length)
    (rest := old.drop (view.byteOffset + xs.length)) found slot (by rw [pieces];exact data)
    (by simp; omega) (by simp; omega)
  exact ⟨final,Runs.bind_normal (k := fun view => writes view 0 xs) (typedSlots object typed) run,
    stored,frame⟩

end Ecma262.Runtime.Uint8Audit
