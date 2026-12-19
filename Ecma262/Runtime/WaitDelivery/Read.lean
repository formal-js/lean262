module

public import Ecma262.Runtime.WaitDelivery.Register

@[expose] public section

namespace Ecma262.Runtime.WaitDelivery

open Memory Buffer
open AsyncFromSyncAudit (Cap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {δ : Dispatch} {r : Realm} {h : Heap} {cap : PromiseCapability}
    {id : RecordId} {obj buf : ObjectId} {c : Cell} {b : BufferSlots}
    {block offset size : Nat} {t : Element} {bs : Bytes}

def sampled (h : Heap) (block offset : Nat) (t : Element) (bs : Bytes) : Heap :=
  DataBlocks.emit h [⟨.read ⟨block,offset,t.size⟩ true true,bs⟩]

theorem read (found : h.objects buf = some c) (slot : c.buffer = some b)
    (data : b.data = some (.shared block size)) (nt : t.noTear true = true)
    (fits : offset + t.size ≤ size) (len : bs.length = t.size) :
    Runs δ h (getValueFromBuffer buf offset t true .sc) (sampled h block offset t bs)
      (.ok (rawBytesToNumeric t bs δ.host.agent.littleEndian len)) := by
  have slots : Runs δ h (bufferSlots buf) h (.ok b) :=
    AtomicsAudit.slots.mpr ⟨rfl,_,found,slot⟩
  have get : Runs δ h (getRawBytesFromSharedBlock (.shared block size) offset t true .sc)
      (sampled h block offset t bs) (.ok bs) :=
    (AtomicsAudit.bytes nt).mpr ⟨fits,len,rfl⟩
  unfold getValueFromBuffer
  apply Runs.bind_normal slots
  rw [data]
  refine .step .resolve ?_
  apply Runs.bind_normal get
  refine .step .agent ?_
  simp only [Program.bind,decodeElement,dite_eq_left len]
  exact .done

/-- The suffix of DoWait after constructing the destination, for both
permitted element types. Recording the actual byte read advances the
index of the first Synchronize event. As elsewhere in the operational
semantics, the global memory model separately restricts possible reads. -/
def enterRead (r : Realm) (k : Waiters.Key) (buf : ObjectId) (t : Element)
    (cap : PromiseCapability) (obj : ObjectId) (expected : Value) : Program Value := do
  AtomicWait.issue (.enter k)
  let seen ← getValueFromBuffer buf k.offset t true .sc
  AtomicWait.waitInSection r k (.promise cap obj) none expected (typedValue seen)

theorem matched (live : Cap r h cap id) (quiet : Quiet h) (blank : h.waiters = {})
    (free : h.objects obj = none) (found : h.objects buf = some c) (slot : c.buffer = some b)
    (data : b.data = some (.shared block size)) (kind : t = .i32 ∨ t = .i64)
    (aligned : offset % 4 = 0) (fits : offset + t.size ≤ size) (len : bs.length = t.size) :
    let δ := (env r).dispatch r.agentSignifier
    let k := Waiters.Key.mk block offset
    let x := registration r (sampled h block offset t bs) k cap id obj
    let expected := typedValue (rawBytesToNumeric t bs δ.host.agent.littleEndian len)
    Waiters.getWaiterList block size offset = some k ∧
    Runs δ (h.set obj (ProxyAudit.empty r)) (enterRead r k buf t cap obj expected)
      x.ownerHeap (.ok (.object obj)) ∧ x.Valid ∧ x.index = h.memoryEvents.length + 1 := by
  intro δ k x expected
  have nt : t.noTear true = true := by rcases kind with rfl|rfl <;> rfl
  have four : 4 ≤ t.size := by rcases kind with rfl|rfl <;> decide
  have lt : offset + 3 < size := by omega
  have ne : buf ≠ obj := by intro eq; subst buf; rw [free] at found; cases found
  have lookup : (observed r h k obj).objects buf = some c := (Heap.get_other _ _ _ _ ne).trans found
  have first : Waiters.Access δ.host.isolatedWaiters r.agentSignifier (.enter k)
      (h.set obj (ProxyAudit.empty r)).waiters {} := by
    change Waiters.Access _ _ _ h.waiters {}
    rw [blank]
    exact .localStep trivial
  refine ⟨ite_eq_left ⟨aligned,lt⟩,?_,valid (h := sampled h block offset t bs)
    (live.keep ⟨fun _ _ e => e,fun _ _ e => e⟩) quiet free k,?_⟩
  · refine .step (.waiter (op := .enter k) (before := {}) (after := initialList r h k)
      (emit := false) first (.enter rfl ⟨(fun _ eq => by cases eq),rfl⟩
        (by intro _ mem; cases mem))) ?_
    exact (read (δ := δ) lookup slot data nt fits len).bind_normal
      (register (r := r) (h := sampled h block offset t bs) (k := k)
        (cap := cap) (id := id) (obj := obj) expected).1
  · simp [x,registration,sampled,DataBlocks.emit]

end Ecma262.Runtime.WaitDelivery
