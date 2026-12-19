module

public import Ecma262.Runtime.WaitDelivery.Schedule
public import Ecma262.Runtime.AtomicsAudit.Async

@[expose] public section

namespace Ecma262.Runtime.WaitDelivery
open Memory
open AsyncFromSyncAudit (Cap)
open PromiseAudit PromiseAudit.States
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {r : Realm} {h : Heap} {k : Waiters.Key} {cap : PromiseCapability}
    {id : RecordId} {obj : ObjectId}

def initialList (r : Realm) (h : Heap) (k : Waiters.Key) :=
  ({} : Waiters.State).enterCriticalSection r.agentSignifier h.memoryEvents.length k

def observed (r : Realm) (h : Heap) (k : Waiters.Key) (obj : ObjectId) :=
  sharing (h.set obj (ProxyAudit.empty r)) (initialList r h k)

def registered (r : Realm) (h : Heap) (k : Waiters.Key) (cap : PromiseCapability) (obj : ObjectId) :=
  {observed r h k obj with
    waitCount := h.waitCount+1
    timeReads := h.timeReads+1
    waiters := (initialList r h k).addWaiter k (record r.agentSignifier cap)}

def left (r : Realm) (h : Heap) (k : Waiters.Key) (cap : PromiseCapability) (obj : ObjectId) :=
  {registered r h k cap obj with
    waiters := parked r.agentSignifier h.memoryEvents.length k cap
    memoryEvents := h.memoryEvents ++ [MemoryEntry.mk .synchronize []]}

def registration (r : Realm) (h : Heap) (k : Waiters.Key)
    (cap : PromiseCapability) (id : RecordId) (obj : ObjectId) : Input :=
  ⟨r,AtomicsAudit.publish (left r h k cap obj) r obj true (.object cap.promise),
    k,cap,id,h.memoryEvents.length⟩

/-- The matched, no-deadline suffix of DoWait. The shared-memory read
has taken place and the original queue was empty. This proof starts at
that boundary, so it makes no assumption about the result of a racy read. -/
theorem register (value : Value) :
    let x := registration r h k cap id obj
    Runs ((env r).dispatch r.agentSignifier) (observed r h k obj)
      (AtomicWait.waitInSection r k (.promise cap obj) none value value)
      x.ownerHeap (.ok (.object obj)) ∧
    x.ownerHeap.objects obj = some (AtomicsAudit.pair r true (.object cap.promise)) := by
  intro x
  refine ⟨?_,Heap.get_set ..⟩
  have blank : (observed r h k obj).objects obj = some (ProxyAudit.empty r) := Heap.get_set ..
  apply (AtomicsAudit.async_iff (initial := home r r.agentSignifier) (opts := {})
    (host := {agentSignifier := r.agentSignifier,virtualClock := true}) (policy := none) blank).mpr
  simp only [AtomicsAudit.AsyncResult,AtomicsAudit.fast,ne_eq,not_true_eq_false,ite_false,reduceCtorEq]
  let s := initialList r h k
  let t := s.addWaiter k (record r.agentSignifier cap)
  let mid := registered r h k cap obj
  refine ⟨⟨mid,none,mid,left r h k cap obj,?_,rfl,?_,rfl⟩,trivial⟩
  · refine ⟨_,h.lastUTC,.virtualNow rfl rfl (Int.le_refl _),rfl,?_⟩
    exact .waiter (op := .add k (record r.agentSignifier cap)) (before := s)
      (after := t) (emit := false) (.localStep ⟨rfl,rfl⟩)
      (.add ⟨ite_eq_left rfl,rfl⟩ (by intro _ mem; cases mem))
  · exact .waiter (op := .leave k) (before := t) (after := parked r.agentSignifier
      h.memoryEvents.length k cap) (emit := true) (.localStep trivial)
      (.leave ⟨ite_eq_left rfl,rfl⟩ rfl (by intro _ mem; cases mem))

def Quiet (h : Heap) :=
  h.contexts = [] ∧ h.promiseJobs = [] ∧ h.waitTimeouts = [] ∧ h.cleanupJobs = []

theorem valid (live : Cap r h cap id) (quiet : Quiet h) (free : h.objects obj = none)
    (k : Waiters.Key) : (registration r h k cap id obj).Valid := by
  refine ⟨live.keep ⟨?_,fun _ _ old => old⟩,quiet.1,quiet.2.1,quiet.2.2.1,quiet.2.2.2,rfl⟩
  intro z c old
  have ne : z ≠ obj := by intro eq; subst z; rw [free] at old; cases old
  simp only [registration,AtomicsAudit.publish,left,registered,observed,sharing,
    Heap.get_other _ _ _ _ ne]
  exact old

end Ecma262.Runtime.WaitDelivery
