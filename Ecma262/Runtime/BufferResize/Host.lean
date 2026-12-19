module

public import Ecma262.Runtime.BufferResize.Abrupt

@[expose] public section

namespace Ecma262.Runtime.BufferResize
open ReferenceRecords
open BufferConstructors.Resize (fallback store updated copied copied_byte copied_length fallback_iff)
open BigIntAudit.Width (index indexCheck)
open Memory (Bytes)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {δ : Dispatch} {o : ObjectId} {r : Realm} {v recv : Value}
  {h m z f : Heap} {n cap : Nat} {b : BufferSlots} {c : Cell} {e : Abrupt} {xs : Bytes}

theorem bound (valid : index δ r v h m (.ok n)) : n < 2^53 := by
  obtain ⟨_,num,_,end'⟩ := followed_ok.mp valid
  cases val : ValueDomain.Word.integer num with
  | inf _ => rw [val,indexCheck] at end'; cases end'.2
  | finite i =>
    rw [val,indexCheck] at end'
    by_cases inside : 0 ≤ i ∧ i < 2^53
    · rw [ite_eq_left inside] at end'
      cases end'.2
      omega
    · rw [ite_eq_right inside] at end'
      cases end'.2

theorem handled (prior : Passed δ r recv v h m o n)
    (call : hook δ o n m f (.ok true)) :
    effect δ r recv v h f (.ok .undefined) ∧ f.detachments o = m.detachments o ∧
      ∃ b, available f o b ∧ b.detached = false ∧ b.byteLength = n :=
  ⟨success_iff.mpr ⟨m,o,n,prior,.inl ⟨call,rfl⟩⟩,
    BufferHook.resize_handled (BufferHook.resize_iff.mpr call)⟩

theorem threw (prior : Passed δ r recv v h m o n)
    (call : hook δ o n m f (.error e)) :
    effect δ r recv v h f (.error e) ∧ f.detachments o = m.detachments o ∧
      ∃ b, available f o b ∧ b.detached = false := by
  obtain ⟨ready,converted,b,cap,present,on,limit,fits⟩ := prior
  obtain ⟨live,seen,attached,_⟩ := call.2.attached
  exact ⟨abrupt_iff.mpr (.inr ⟨o,ready,.inr ⟨m,n,b,converted,present,
    .inr ⟨on,cap,limit,.inr ⟨fits,.inl call⟩⟩⟩⟩),call.2.unchanged,live,seen,attached⟩

/-- The unhandled hook need not be inert. The data block, length,
allocation check, and cell updated by the fallback are all from its
*output* heap. The only precondition on the data is a coherent local
ArrayBuffer representation there. -/
theorem unhandled (prior : Passed δ r recv v h m o n)
    (call : hook δ o n m z (.ok false)) (found : z.objects o = some c)
    (slot : c.buffer = some b) (bytes : b.data = some (.localBytes xs))
    (size : b.byteLength = xs.length) :
    if δ.host.canAllocate z n false then
      effect δ r recv v h (store z o c b xs n) (.ok .undefined)
    else effect δ r recv v h z (.error (.fault .rangeError)) := by
  have small := bound prior.2.1
  split
  · refine success_iff.mpr ⟨m,o,n,prior,.inr ⟨z,call,?_⟩⟩
    rw [fallback_iff found slot bytes size,ite_eq_left ⟨small,by assumption⟩]
    exact ⟨rfl,rfl⟩
  · obtain ⟨ready,converted,src,cap,present,on,limit,fits⟩ := prior
    refine abrupt_iff.mpr (.inr ⟨o,ready,.inr ⟨m,n,src,converted,present,
      .inr ⟨on,cap,limit,.inr ⟨fits,.inr ⟨z,call,?_⟩⟩⟩⟩⟩)
    rw [fallback_iff found slot bytes size,ite_eq_right (by simp [*])]
    exact ⟨rfl,rfl⟩

/-- The copied prefix and zero extension are byte-for-byte specified.
Retired blocks are kept in order for pending memory accesses. No other
object, detachment count, or shared memory event is changed. -/
theorem stored (n : Nat) :
    let next := store h o c b xs n
    let b' := updated b xs n
    next.objects o = some {c with buffer := some b'} ∧
    b'.data = some (.localBytes (copied xs n)) ∧ b'.byteLength = n ∧
    (copied xs n).length = n ∧
    (∀ i, (copied xs n)[i]? =
      if i < n then if i < xs.length then xs[i]? else some 0 else none) ∧
    b'.maxByteLength = b.maxByteLength ∧ b'.detachKey = b.detachKey ∧
    b'.retired = b.retired ++ [xs] ∧
    (∀ i, i ≠ o → next.objects i = h.objects i) ∧
    next.detachments = h.detachments ∧ next.memoryEvents = h.memoryEvents := by
  refine ⟨Heap.get_set ..,rfl,rfl,copied_length _ _,copied_byte _ _,rfl,rfl,rfl,
    fun _ ne => Heap.get_other _ _ _ _ ne,?_,rfl⟩
  funext i
  simp [store,Heap.set,updated,BufferSlots.detached]

end Ecma262.Runtime.BufferResize
