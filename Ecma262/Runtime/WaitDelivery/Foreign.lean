module

public import Ecma262.Runtime.WaitDelivery.Owner

@[expose] public section

namespace Ecma262.Runtime.WaitDelivery
open Memory
open JobSchedule (RunJobAt)
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

/-- The local heap on each agent has its own object identifiers. Only
the cluster's waiter state is shared across this hand-off. -/
def sharing (h : Heap) (s : Waiters.State) := {h with waiters := s}

def empty : Heap := {objects := fun _ => none,envs := fun _ => none}

def record (a : Nat) (cap : PromiseCapability) : Waiters.Record := ⟨a,some cap,none,.ok⟩

def parked (a i : Nat) (k : Waiters.Key) (cap : PromiseCapability) :=
  ((({} : Waiters.State).enterCriticalSection a i k).addWaiter k (record a cap)).leaveCriticalSection
    a i k

def acquired (a i : Nat) (k : Waiters.Key) (cap : PromiseCapability) :=
  (parked a i k cap).enterCriticalSection (a+1) 0 k

def removed (a i : Nat) (k : Waiters.Key) (cap : PromiseCapability) :=
  ((acquired a i k cap).removeWaiters k none).2

def posted (a i : Nat) (k : Waiters.Key) (cap : PromiseCapability) :=
  ((removed a i k cap).popNotification k).enqueue a cap .ok

def released (a i : Nat) (k : Waiters.Key) (cap : PromiseCapability) :=
  (posted a i k cap).leaveCriticalSection (a+1) 1 k

def sender (a i : Nat) (k : Waiters.Key) (cap : PromiseCapability) :=
  sharing empty (parked a i k cap)

def removedHeap (a i : Nat) (k : Waiters.Key) (cap : PromiseCapability) : Heap :=
  {empty with waiters := removed a i k cap, memoryEvents := [⟨.synchronize,[]⟩]}

def postedHeap (a i : Nat) (k : Waiters.Key) (cap : PromiseCapability) : Heap :=
  {empty with waiters := posted a i k cap, memoryEvents := [⟨.synchronize,[]⟩]}

def after (a i : Nat) (k : Waiters.Key) (cap : PromiseCapability) : Heap :=
  {empty with waiters := released a i k cap, memoryEvents := [⟨.synchronize,[]⟩,⟨.synchronize,[]⟩]}

def signal (k : Waiters.Key) : Program Unit :=
  (AtomicsAudit.inQueue none k).bind fun _ => .done ()

variable {a i : Nat} {k : Waiters.Key} {cap : PromiseCapability} {r : Realm}

theorem parked_list :
    ((parked a i k cap).lists k).waiters = [record a cap] ∧
    ((parked a i k cap).lists k).mostRecentLeaveEvent = some ⟨a,i⟩ := by
  simp [parked,Waiters.State.leaveCriticalSection,Waiters.State.addWaiter,
    Waiters.State.setWaiters,Waiters.State.enterCriticalSection,Waiters.State.modify]

theorem acquired_eq :
    acquired a i k cap =
    {parked a i k cap with
      ownership := (k,some (a+1)) :: (parked a i k cap).ownership
      syncs := [⟨a,i⟩,⟨a+1,0⟩]
      edges := [(⟨a,i⟩,⟨a+1,0⟩)]} := by
  rw [acquired,Waiters.State.enterCriticalSection,parked_list.2]
  rfl

theorem released_jobs (target : Nat) :
    (released a i k cap).jobs target = if target = a then [(cap,.ok)] else [] := by
  simp [released,Waiters.State.leaveCriticalSection,posted,Waiters.State.enqueue,
    Waiters.State.modify,Waiters.State.popNotification,removed,Waiters.State.removeWaiters,
    Waiters.State.setWaiters,acquired_eq]
  split <;> rfl

theorem released_idle (target : Nat) :
    (released a i k cap).sleeping target = none ∧
      ∀ key, (released a i k cap).owner key ≠ some target := by
  rw [released,posted,removed,acquired_eq]
  refine ⟨rfl,?_⟩
  intro key
  change Waiters.State.owners [(k,none),(k,some (a+1)),(k,none),(k,some a)] key ≠ some target
  by_cases eq : key = k <;> simp [Waiters.State.owners,Waiters.State.modify,eq]

/-- Exact trace of the notifying agent. The first and last transitions
are in the sender's event log at local indices 0 and 1. -/
structure Handoff (a i : Nat) (k : Waiters.Key) (cap : PromiseCapability) (canBlock : Bool) :
    Prop where
  enter : Waiters.Step (a+1) 0 canBlock (parked a i k cap) (.enter k) (acquired a i k cap) () true
  take : Waiters.Step (a+1) 1 canBlock (acquired a i k cap) (.removeMany k none)
    (removed a i k cap) [record a cap] false
  post : Waiters.Step (a+1) 1 canBlock (removed a i k cap) (.notify k (record a cap))
    (posted a i k cap) (.enqueue a cap .ok) false
  leave : Waiters.Step (a+1) 1 canBlock (posted a i k cap) (.leave k) (released a i k cap) () true

theorem handoff (a i : Nat) (k : Waiters.Key) (cap : PromiseCapability) (canBlock : Bool) :
    Handoff a i k cap canBlock := by
  let start := parked a i k cap
  let mid := acquired a i k cap
  have unheld : start.Free (a+1) k := by
    constructor
    · intro j
      change Waiters.State.owners [(k,none),(k,some a)] j ≠ some (a+1)
      by_cases eq : j = k <;> simp [Waiters.State.owners,Waiters.State.modify,eq]
    · exact ite_eq_left rfl
  have fresh : start.Fresh (a+1) 0 := by
    intro e mem
    change e ∈ [Waiters.Sync.mk a i] at mem
    cases List.mem_singleton.mp mem
    exact fun eq => False.elim (Nat.ne_of_lt (Nat.lt_succ_self a) eq)
  have take : (mid.removeWaiters k none).1 = [record a cap] := by
    simp [mid,acquired_eq,Waiters.State.removeWaiters,parked_list.1]
  have held : mid.Held (a+1) k := by
    rw [show mid = _ from acquired_eq]
    exact ⟨ite_eq_left rfl,rfl⟩
  have clean : mid.pending k = [] := by rw [show mid = _ from acquired_eq]; rfl
  have emit : ((start.lists k).mostRecentLeaveEvent.isSome) = true := by
    rw [show (start.lists k).mostRecentLeaveEvent = _ from parked_list.2]; rfl
  have entered := @Waiters.Step.enter (a+1) 0 canBlock
    start k rfl unheld fresh
  rw [emit] at entered
  have releasedStep : (posted a i k cap).Held (a+1) k ∧
      (posted a i k cap).pending k = [] ∧ (posted a i k cap).Fresh (a+1) 1 := by
    rw [posted,removed,acquired_eq]
    refine ⟨⟨ite_eq_left rfl,rfl⟩,?_,?_⟩
    · simp [Waiters.State.enqueue,Waiters.State.popNotification,Waiters.State.modify,
        Waiters.State.removeWaiters,parked_list.1]
    · intro e mem
      change e ∈ [Waiters.Sync.mk a i,Waiters.Sync.mk (a+1) 0] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl
      · exact fun eq => False.elim (Nat.ne_of_lt (Nat.lt_succ_self a) eq)
      · exact fun _ => Nat.zero_lt_one
  have pending : (removed a i k cap).Held (a+1) k := by
    rw [removed,acquired_eq]
    exact ⟨ite_eq_left rfl,rfl⟩
  have first : (removed a i k cap).pending k = [record a cap] := by
    rw [removed,acquired_eq]
    simp [Waiters.State.removeWaiters,Waiters.State.modify,parked_list.1]
  refine ⟨entered,?_,.enqueue (rest := []) pending first rfl (Nat.ne_of_lt (Nat.lt_succ_self _)),
    .leave releasedStep.1 releasedStep.2.1 releasedStep.2.2⟩
  rw [←take]
  exact .removeMany held clean

theorem interleave (a i : Nat) (k : Waiters.Key) (cap : PromiseCapability) :
    Waiters.Interleave a (parked a i k cap) (released a i k cap) := by
  have hf := handoff a i k cap false
  have other : a+1 ≠ a := Nat.succ_ne_self _
  exact .next other (by trivial) hf.enter (.next other (by trivial) hf.take
    (.next other (by trivial) hf.post (.next other (by trivial) hf.leave .refl)))

theorem synchronization :
    (released a i k cap).syncs = [⟨a,i⟩,⟨a+1,0⟩,⟨a+1,1⟩] ∧
    (released a i k cap).edges = [(⟨a,i⟩,⟨a+1,0⟩)] := by
  rw [released,posted,removed,acquired_eq]
  exact ⟨rfl,rfl⟩

/-- A foreign notification enqueues a resolver job even in an agent
with no ECMAScript objects at all. In particular, it never attempts to
read the owner's resolver or Promise object at the sender. -/
theorem enqueue (r : Realm) (a i : Nat) (k : Waiters.Key) (cap : PromiseCapability) :
    Executes ((env r).dispatch (a+1)) (prepared (home r (a+1)) (removedHeap a i k cap))
      (.waiter (.notify k (record a cap)))
      (prepared (home r (a+1)) (postedHeap a i k cap)) (.ok (.enqueue a cap .ok)) := by
  exact .waiter (op := .notify k (record a cap)) (before := removed a i k cap)
    (after := posted a i k cap) (emit := false) (.localStep trivial)
    (handoff a i k cap _).post


theorem in_queue (r : Realm) (a i : Nat) (k : Waiters.Key) (cap : PromiseCapability) :
    Runs ((env r).dispatch (a+1)) (prepared (home r (a+1)) (sender a i k cap))
      (AtomicsAudit.inQueue none k)
      (prepared (home r (a+1)) (after a i k cap)) (.ok (.number (Number.ofInt 1))) := by
  let start := parked a i k cap
  let mid := acquired a i k cap
  let frame := home r (a+1)
  let step := prepared frame {empty with waiters := mid, memoryEvents := [⟨.synchronize,[]⟩]}
  have hf := handoff a i k cap (((env r).dispatch (a+1)).host.agentCanSuspend)
  apply AtomicsAudit.queue_iff.mpr
  refine ⟨step,prepared frame (removedHeap a i k cap),prepared frame (postedHeap a i k cap),
    [record a cap],?_,?_,.cons (.enqueue (enqueue r a i k cap)) .nil,?_,rfl⟩
  · exact .waiter (op := .enter k) (before := start) (after := mid)
      (emit := true) (.localStep trivial) hf.enter
  · exact .waiter (op := .removeMany k none) (before := mid) (after := removed a i k cap)
      (emit := false) (.localStep trivial) hf.take
  · exact .waiter (op := .leave k) (before := posted a i k cap) (after := released a i k cap)
      (emit := true) (.localStep trivial)
      hf.leave

theorem sender_run (r : Realm) (a i : Nat) (k : Waiters.Key) (cap : PromiseCapability) :
    RunJobAt (env r) (a+1) (sender a i k cap) (.generic (home r (a+1)) (signal k))
      (prepared (home r (a+1)) (sender a i k cap))
      (prepared (home r (a+1)) (after a i k cap)) (after a i k cap) := by
  refine .run (local_agent ..) rfl .generic (.step .replaceContexts .done) ?_
    (.generic ((in_queue r a i k cap).bind_normal .done)) (.step .replaceContexts .done) rfl
  refine ⟨?_,?_,trivial⟩
  · intro x eq; cases eq; rfl
  · intro ctx mem; cases List.mem_singleton.mp mem; rfl

end Ecma262.Runtime.WaitDelivery
