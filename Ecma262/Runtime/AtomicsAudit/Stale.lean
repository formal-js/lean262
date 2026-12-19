module

public import Ecma262.Runtime.AtomicsAudit.Timer

@[expose] public section

namespace Ecma262.Runtime.AtomicsAudit
open StandardObjects
open WeakConstructors (Entry enter wrap)
open Memory.Waiters (Deadline)
open AtomicWait (Mode Destination)
open CollectionKeys (normal)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {fn err : ObjectId} {op : Method} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {v : Value} {k : Memory.Waiters.Key}
local notation "dispatch" => ecmaDispatch initial opts host policy

open Memory Waiters
variable {dur : Option Nat} {seen : Value} {d : Deadline} {w : Waiters.Record}
  {count : Option Nat}

theorem self {α} {op : Op α} {s before : State} (access : Access true a op s before) :
    before = s := by
  cases access with
  | localStep => rfl
  | cluster => contradiction

def unchanged (h final : Heap) : {α : Type} → Command α → Prop
  | _, .now => final.waiters = h.waiters
  | _, .recordRead .. => final.waiters = h.waiters
  | _, _ => True

theorem unaffected {α} {cmd : Command α} {out : Outcome α} (step : Executes δ h cmd final out) :
    unchanged h final cmd := by
  cases step <;> first | exact True.intro | rfl

def transitions (a i : Nat) (s post : State) : {α : Type} → Op α → Prop
  | _, .enter k => post = s.enterCriticalSection a i k
  | _, .leave k => post = s.leaveCriticalSection a i k
  | _, .suspend k w => post = s.suspendThisAgent a i k w
  | _, .resume k w now => post = s.resume a i k ∧
      ∃ sl, s.sleeping a = some sl ∧ sl.record = w ∧ Wake sl now
  | _, .removeMany k n => post = (s.removeWaiters k n).2
  | _, _ => True

theorem state_of_step {a i can s state α} {op : Op α} {x emit}
    (step : Step a i can s op state x emit) : transitions a i s state op := by
  cases step <;> first | exact True.intro | rfl | skip
  case resume asleep _ same cause _ _ => exact ⟨rfl,_,asleep,same,cause⟩

theorem isolated {α} {op : Op α} {out : Outcome α}
    (alone : δ.host.isolatedWaiters = true) (step : Executes δ h (.waiter op) final out) :
    transitions δ.host.agentSignifier h.memoryEvents.length h.waiters final.waiters op := by
  obtain ⟨_,_,_,_,access,go,rfl,_⟩ := effect step
  rw [alone] at access
  cases self access
  exact state_of_step go

theorem Added.isolated (added : Added δ h final k dest dur d) (alone : δ.host.isolatedWaiters = true) :
    final.waiters = h.waiters.addWaiter k (record δ dest d) ∧
      ∀ prior ∈ (h.waiters.lists k).waiters, prior.signature ≠ (record δ dest d).signature := by
  obtain ⟨_,_,now,_,add⟩ := added
  obtain ⟨_,_,_,_,access,step,rfl,_⟩ := effect add
  rw [alone] at access
  cases self access
  rw [← show _ = h.waiters from unaffected now]
  exact action_of_step step

theorem entered (s : State) (a i : Nat) (k : Memory.Waiters.Key) :
    (s.enterCriticalSection a i k).lists = s.lists ∧
    (s.enterCriticalSection a i k).sleeping = s.sleeping := by
  unfold State.enterCriticalSection
  split <;> exact ⟨rfl,rfl⟩

theorem left (s : State) (a i : Nat) (k : Memory.Waiters.Key) :
    ((s.leaveCriticalSection a i k).lists k).waiters = (s.lists k).waiters := by
  simp [State.leaveCriticalSection,State.modify]

/-- In isolation there can be no notification between release and
re-entry. A completed synchronous matched wait therefore timed out.
The pinned algorithm leaves precisely the appended blocking record. -/
theorem Blocking.stale (blocked : Blocking δ h final k dur)
    (alone : δ.host.isolatedWaiters = true) :
    ∃ d now, Deadline.due d (now : Date.Time).val ∧
      (final.waiters.lists k).waiters = (h.waiters.lists k).waiters ++ [record δ .blocking d] ∧
      final.waiters.sleeping δ.host.agentSignifier = none := by
  obtain ⟨m,d,sleep,resumed,added,suspend,resume,leave⟩ := blocked
  have a := (added.isolated alone).1
  have b : sleep.waiters = _ := isolated alone suspend
  have c : final.waiters = _ := isolated alone leave
  rcases effect resume with notified|⟨_,now,clock,timed⟩
  · obtain ⟨_,sl,asleep,_,cause⟩ := isolated alone notified
    rw [b] at asleep
    simp only [State.suspendThisAgent,State.setSleep,State.modify,ite_true,
      Option.some.injEq] at asleep
    subst sl
    cases cause with | notification => contradiction
  · obtain ⟨prior,_,_,_,access,step,_,_⟩ := effect timed
    obtain ⟨_,due⟩ := action_of_step step
    obtain ⟨back,_⟩ := isolated alone timed
    refine ⟨d,now,due _ rfl,?_,?_⟩
    · rw [c,left,back,show _ = sleep.waiters from unaffected clock,b,a]
      simp only [State.resume,State.setSleep,(entered ..).1,State.suspendThisAgent,left,
        State.addWaiter,State.setWaiters,State.modify,ite_true]
    · rw [c,back]
      simp [State.leaveCriticalSection,State.resume,State.setSleep,State.modify]

/-- No subsequent matched wait can register again at this location
while an earlier record with the same blocking signature remains. -/
theorem no_retry (alone : δ.host.isolatedWaiters = true)
    (stale : record δ .blocking d ∈ (h.waiters.lists k).waiters) :
    ¬ Blocking δ h final k dur := by
  rintro ⟨_,_,_,_,added,_⟩
  exact (added.isolated alone).2 _ stale rfl

theorem no_wake (alone : δ.host.isolatedWaiters = true)
    (awake : h.waiters.sleeping δ.host.agentSignifier = none) :
    ¬ Delivery δ k (record δ .blocking d) h final := by
  intro go
  cases go with
  | wake step =>
    obtain ⟨_,access,_,_,_,sleeping,_⟩ := notified step
    rw [alone] at access
    cases self access
    cases awake.symm.trans sleeping
  | enqueue step | resolve step _ =>
    obtain ⟨_,_,_,promise,_⟩ := notified step
    contradiction

theorem no_notify (alone : δ.host.isolatedWaiters = true)
    (awake : h.waiters.sleeping δ.host.agentSignifier = none)
    (stale : (h.waiters.lists k).waiters = [record δ .blocking d])
    (positive : count ≠ some 0) : ¬ Notified δ h final count k v := by
  rintro ⟨mid,after,_,_,enter,remove,all,_,_⟩
  have enteredState : mid.waiters = _ := isolated alone enter
  have popped : after.waiters = _ := isolated alone remove
  obtain ⟨_,access,list,_⟩ := removed remove
  rw [alone] at access
  cases self access
  rw [enteredState,(entered ..).1,stale] at list
  rw [list] at all
  have still : after.waiters.sleeping δ.host.agentSignifier = none := by
    rw [popped]
    change mid.waiters.sleeping _ = none
    rw [enteredState,(entered ..).2,awake]
  cases count with
  | none => cases all with | cons first _ => exact no_wake alone still first
  | some n =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [Option.getD_some,List.length_cons,List.length_nil,Nat.zero_add,
        Nat.min_eq_right (show 1 ≤ n+1 by omega)] at all
      cases all with | cons first _ => exact no_wake alone still first
end Ecma262.Runtime.AtomicsAudit
