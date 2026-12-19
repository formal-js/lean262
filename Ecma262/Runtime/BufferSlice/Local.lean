module

public import Ecma262.Runtime.BufferSlice.Effects

@[expose] public section

namespace Ecma262.Runtime.BufferSlice
open Memory DataBlocks ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r : Realm} {h z : Heap} {o target : ObjectId} {c d : Cell}
  {initial src dst : BufferSlots} {isShared : Bool} {first requested : Nat}
  {xs ys : Bytes} {out : Outcome Value}

theorem inspect (found : h.objects o = some c) (slot : c.buffer = some src)
    (kind : src.isShared = isShared) (k : ObjectId × BufferSlots → Effect α) :
    followed (BufferPublic.receiver (.object o) isShared) k h = k (o,src) h := by
  rw [BufferPublic.receiver,ArgumentAudit.expectObject,followed_success,OperatorsAudit.followed_assoc]
  funext z out
  simp only [followed,objectSlot,found,Option.some.injEq,Except.ok.injEq,
    reduceCtorEq,and_false,exists_false,false_and,or_false]
  apply propext
  constructor
  · rintro ⟨mid,cell,⟨_,rfl,rfl,rfl⟩,rest⟩
    simp only [slot,kind,beq_self_eq_true,ite_true] at rest
    exact (show followed (success (o,src)) k = k (o,src) from followed_success ..) ▸
      (show followed (success (o,src)) k mid z out from rest)
  · intro pass
    refine ⟨_,_,⟨c,rfl,rfl,rfl⟩,?_⟩
    simp only [slot,kind,beq_self_eq_true,ite_true]
    exact .inl ⟨_,_,⟨rfl,rfl⟩,pass⟩

theorem slots_read (found : h.objects o = some c) (slot : c.buffer = some src)
    (k : BufferSlots → Effect α) :
    followed (slots o) k h = k src h := by
  funext z out
  apply propext
  constructor
  · rintro (⟨_,_,⟨_,_,live,stored,eq,p⟩,rest⟩|⟨_,⟨_,_,_,_,_,bad⟩,_⟩)
    · cases Option.some.inj (found.symm.trans live)
      cases Option.some.inj (slot.symm.trans stored)
      cases p; cases eq; exact rest
    · contradiction
  · exact fun p => .inl ⟨_,_,⟨_,_,found,slot,rfl,rfl⟩,p⟩

theorem finish_local (found : h.objects target = some c) (slot : c.buffer = some dst)
    (data : dst.data = some (.localBytes ys)) (read : first + count ≤ xs.length)
    (write : count ≤ ys.length) :
    finish δ target (some (.localBytes xs)) first count h z out ↔
      z = store h target c dst (replaceBytes ys 0 (slice xs first count)) ∧
      out = .ok (.object target) := by
  simp only [finish,followed,run,BufferSlice.local_copy found slot data read write,
    reduceCtorEq,and_false,false_and,exists_false,or_false,success]
  constructor
  · rintro ⟨_,_,⟨rfl,_⟩,rest⟩; exact rest
  · exact fun p => ⟨_,(),⟨rfl,True.intro⟩,p⟩

/-- The two possible destination stores. With a positive available range
and a zero request the concrete runtime still executes CopyDataBlockBytes
with count zero. At or beyond the current source length it bypasses it. -/
def localResult (h : Heap) (target : ObjectId) (d : Cell) (dst : BufferSlots)
    (xs ys : Bytes) (first requested : Nat) : Heap :=
  if first < xs.length then store h target d dst (payload xs ys first requested) else h

theorem local_after (found : h.objects o = some c) (slot : c.buffer = some src)
    (data : src.data = some (.localBytes xs)) (size : src.byteLength = xs.length)
    (atTarget : h.objects target = some d) (buffer : d.buffer = some dst)
    (dest : dst.data = some (.localBytes ys)) (space : dst.byteLength = ys.length)
    (distinct : target ≠ o) (room : requested ≤ ys.length) :
    after δ false o target initial first requested h z out ↔
      z = localResult h target d dst xs ys first requested ∧ out = .ok (.object target) := by
  have brand : dst.isShared = false := by simp [BufferSlots.isShared,dest]
  have receiver : src.detached = false := by simp [BufferSlots.detached,data]
  have result : dst.detached = false := by simp [BufferSlots.detached,dest]
  rw [after,inspect atTarget buffer brand]
  simp only [Bool.false_eq_true,ite_false,ordinary,result,space,
    show (target == o) = false from beq_eq_false_iff_ne.mpr distinct,
    decide_eq_false (Nat.not_lt.mpr room),Bool.or_self,slots_read found slot,receiver,size,data,
    localResult]
  split
  · exact finish_local atTarget buffer dest (by omega) (by omega)
  · rfl

end Ecma262.Runtime.BufferSlice
