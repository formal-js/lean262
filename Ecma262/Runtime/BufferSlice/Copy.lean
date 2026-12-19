module

public import Ecma262.Runtime.BufferConstructors.Slots
public import Ecma262.Runtime.DataBlocks
public import Ecma262.Runtime.ArrayMoves.Arithmetic
public import Ecma262.Runtime.PromiseAudit.Species

@[expose] public section

namespace Ecma262.Runtime.BufferSlice
open Memory DataBlocks ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h z : Heap} {o : ObjectId} {c : Cell} {b : BufferSlots}
  {first count capacity room src dst : Nat} {xs ys : Bytes}
  {out : Outcome Unit}

def store (h : Heap) (o : ObjectId) (c : Cell) (b : BufferSlots) (ys : Bytes) :=
  h.set o {c with buffer := some {b with data := some (.localBytes ys)}}

theorem save (found : h.objects o = some c) :
    Runs δ h (setBufferSlots o b) z out ↔
      z = h.set o {c with buffer := some b} ∧ out = .ok () := by
  constructor
  · intro ran
    cases ran with
    | step read tail =>
      obtain ⟨_,live,rfl,rfl⟩ := Sharing.local_step read
      cases Option.some.inj (found.symm.trans live)
      cases tail with
      | step write done =>
        obtain ⟨rfl,rfl⟩ := Sharing.local_step write
        cases done
        exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .step (.read found) (.step (.write found) .done)

theorem local_copy (found : h.objects o = some c) (slot : c.buffer = some b)
    (data : b.data = some (.localBytes ys)) (read : first + count ≤ xs.length)
    (write : count ≤ ys.length) :
    Runs δ h (copyIntoBuffer o (.localBytes xs) first count) z out ↔
      z = store h o c b (replaceBytes ys 0 (slice xs first count)) ∧ out = .ok () := by
  have kind : b.isShared = false := by simp [BufferSlots.isShared,data]
  simp only [copyIntoBuffer,Bind.bind]
  rw [BufferConstructors.read_slots found slot,EnvironmentRecords.required_iff,data]
  simp only [Option.some.injEq,exists_eq_left',kind,Bool.false_eq_true,ite_false,
    Conventions.question_iff,DataBlocks.local_copy read (by simpa using write : 0+count ≤ ys.length),
    reduceCtorEq,and_false,false_and,exists_false,or_false,Except.ok.injEq,
    store]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,rest⟩; exact (save found).mp rest
  · exact fun rest => ⟨_,_,⟨rfl,rfl⟩,(save found).mpr rest⟩

theorem shared_copy (found : h.objects o = some c) (slot : c.buffer = some b)
    (data : b.data = some (.shared dst room)) (distinct : src ≠ dst)
    (read : first + count ≤ capacity) (write : count ≤ room) :
    Runs δ h (copyIntoBuffer o (.shared src capacity) first count) z out ↔
      ∃ chosen : Bytes, chosen.length = count ∧
        z = emit h (pairEvents src first dst 0 (List.range count) chosen) ∧ out = .ok () := by
  have kind : b.isShared = true := by simp [BufferSlots.isShared,data]
  simp only [copyIntoBuffer,Bind.bind]
  rw [BufferConstructors.read_slots found slot,EnvironmentRecords.required_iff,data]
  simp only [Option.some.injEq,exists_eq_left',kind,ite_true,Conventions.question_iff,
    DataBlocks.shared_copy distinct read (by simpa using write : 0+count ≤ room),
    reduceCtorEq,and_false,false_and,exists_false,or_false,Except.ok.injEq]
  constructor
  · rintro ⟨_,_,⟨chosen,sz,rfl,rfl⟩,done⟩
    cases done
    exact ⟨chosen,sz,rfl,rfl⟩
  · rintro ⟨chosen,sz,rfl,rfl⟩
    exact ⟨_,_,⟨chosen,sz,rfl,rfl⟩,.done⟩

/-- The last bytes are left untouched. They are zero only if the
species constructor supplied a zero-initialized result. -/
def payload (xs ys : Bytes) (first requested : Nat) : Bytes :=
  replaceBytes ys 0 (slice xs first (min requested (xs.length-first)))

theorem payload_length (room : requested ≤ ys.length) :
    (payload xs ys first requested).length = ys.length := by
  rw [payload,replace_length (by simp [slice]; omega)]

theorem payload_at (room : requested ≤ ys.length) (k : Nat) :
    (payload xs ys first requested)[k]? =
      if k < requested ∧ first+k < xs.length then xs[first+k]? else ys[k]? := by
  rw [payload,at_byte (by simp [slice]; omega)]
  simp only [slice,List.length_take,List.length_drop,List.getElem?_take,List.getElem?_drop,
    Nat.sub_zero,Nat.zero_le,true_and]
  split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)

theorem zero_tail (k : Nat) :
    (payload xs (zeros requested) first requested)[k]? =
      if k < requested then if first+k < xs.length then xs[first+k]? else some 0 else none := by
  rw [payload_at (by simp [zeros])]
  by_cases inRange : k < requested <;> simp [zeros,inRange]

end Ecma262.Runtime.BufferSlice
