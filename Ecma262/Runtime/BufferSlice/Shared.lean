module

public import Ecma262.Runtime.BufferSlice.Local

@[expose] public section

namespace Ecma262.Runtime.BufferSlice
open Memory DataBlocks ReferenceRecords Sharing
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def length (δ : Dispatch) (p : Payload) (h z : Heap) (n : Nat) : Prop :=
  match p.lengthBlock with
  | none => z = h ∧ n = p.capacity
  | some id => ∃ bs : Bytes, bs.length = 8 ∧ z = emit h [lengthRead id .sc bs] ∧
      n = Buffer.unpack (Buffer.endian δ.host.agent.littleEndian bs)

variable {δ : Dispatch} {h z : Heap} {o target : ObjectId}
  {src dst : Payload} {first count : Nat} {out : Outcome Value}

theorem length_eq (live : dst.Available h target) :
    run δ (arrayBufferByteLength target .sc) h z result ↔
      ∃ n, length δ dst h z n ∧ result = .ok n := by
  unfold run length
  cases grow : dst.lengthBlock with
  | some id =>
    rw [Payload.growable live grow]
    constructor
    · rintro ⟨_,sz,rfl,rfl⟩
      exact ⟨_,⟨_,sz,rfl,rfl⟩,rfl⟩
    · rintro ⟨_,⟨_,sz,rfl,rfl⟩,rfl⟩
      exact ⟨_,sz,rfl,rfl⟩
  | none =>
    obtain ⟨_,_,found,slot⟩ := live
    simp only [arrayBufferByteLength,Bind.bind,BufferConstructors.read_slots found slot,
      dst.shared.2.2.1,grow,Option.isSome_none,Bool.false_eq_true,ite_false,dst.shared.2.1]
    simp only [Payload.slots,grow,pure]
    constructor
    · intro p; cases p; exact ⟨_,⟨rfl,rfl⟩,rfl⟩
    · rintro ⟨_,⟨rfl,rfl⟩,rfl⟩; exact .done

theorem length_objects (observed : length δ dst h z n) : z.objects = h.objects := by
  unfold length at observed
  split at observed
  · rw [observed.1]
  · obtain ⟨_,_,rfl,_⟩ := observed; rfl

theorem same_block (live : dst.Available h target) (eq : src.data = dst.data) :
    after δ true o target src.slots first count h = failure .typeError h := by
  obtain ⟨_,_,found,slot⟩ := live
  rw [after,inspect found slot dst.shared.1]
  simp only [ite_true,shared,sameSharedBlock,src.shared.2.2.2,dst.shared.2.2.2,eq,beq_self_eq_true]

def transferEvents (src dst : Payload) (first count : Nat) (h z : Heap)
    (target : ObjectId) (out : Outcome Value) : Prop :=
  ∃ chosen : Bytes, chosen.length = count ∧
    z = emit h (pairEvents src.data first dst.data 0 (List.range count) chosen) ∧
    out = .ok (.object target)

theorem finish_shared (found : h.objects target = some c) (slot : c.buffer = some dst.slots)
    (distinct : src.data ≠ dst.data) (read : first + count ≤ src.capacity)
    (write : count ≤ dst.capacity) :
    finish δ target src.slots.data first count h z out ↔
      transferEvents src dst first count h z target out := by
  simp only [src.shared.2.2.2,finish,followed,run,
    BufferSlice.shared_copy found slot dst.shared.2.2.2 distinct read write,
    reduceCtorEq,and_false,false_and,exists_false,or_false,success,transferEvents]
  constructor
  · rintro ⟨_,_,⟨xs,sz,rfl,_⟩,rfl,rfl⟩
    exact ⟨xs,sz,rfl,rfl⟩
  · rintro ⟨xs,sz,rfl,rfl⟩
    exact ⟨_,(),⟨xs,sz,rfl,True.intro⟩,rfl,rfl⟩

/-- For disjoint backings a growable destination adds one seq-cst
length read prior to the alternating unordered read/write pairs. A
shorter observed length instead gives TypeError with that read retained. -/
theorem shared_after (live : dst.Available h target) (distinct : src.data ≠ dst.data)
    (read : first + count ≤ src.capacity) (write : count ≤ dst.capacity) :
    after δ true o target src.slots first count h z out ↔
    ∃ mid n, length δ dst h mid n ∧
      if n < count then z = mid ∧ out = .error (.fault .typeError)
      else transferEvents src dst first count mid z target out := by
  obtain ⟨c,found,slot⟩ := live.2
  rw [after,inspect found slot dst.shared.1]
  have diff : sameSharedBlock src.slots dst.slots = false := by
    simp [sameSharedBlock,src.shared.2.2.2,dst.shared.2.2.2,distinct]
  simp only [ite_true,shared,diff,Bool.false_eq_true,ite_false,followed,length_eq live,
    Except.ok.injEq,reduceCtorEq,and_false,false_and,exists_false,or_false]
  constructor
  · rintro ⟨mid,n,⟨_,observed,rfl⟩,rest⟩
    refine ⟨_,_,observed,?_⟩
    have still : mid.objects target = some c := by rw [length_objects observed,found]
    split at rest
    · rw [ite_eq_left (by assumption)]; exact rest
    · rw [ite_eq_right (by assumption)]
      exact (finish_shared still slot distinct read write).mp rest
  · rintro ⟨mid,n,observed,rest⟩
    refine ⟨mid,n,⟨n,observed,rfl⟩,?_⟩
    have still : mid.objects target = some c := by rw [length_objects observed,found]
    split at rest
    · rw [ite_eq_left (by assumption)]; exact rest
    · rw [ite_eq_right (by assumption)]
      exact (finish_shared still slot distinct read write).mpr rest

end Ecma262.Runtime.BufferSlice
