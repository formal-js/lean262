module

public import Ecma262.Runtime.WaitDelivery.Foreign

@[expose] public section

namespace Ecma262.Runtime.WaitDelivery
open Memory
open JobSchedule (Trace Job Delivery Enqueue)
open AsyncFromSyncAudit (Cap)
open PromiseAudit.States
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- A queue with one waiter. The capability still has the original
unspent resolving functions, and no reactions have yet been attached. -/
structure Input where
  realm : Realm
  ownerHeap : Heap
  key : Waiters.Key
  cap : PromiseCapability
  id : RecordId
  index : Nat

namespace Input
variable (x : Input)

abbrev target := x.realm.agentSignifier

def Valid : Prop :=
  Cap x.realm x.ownerHeap x.cap x.id ∧ x.ownerHeap.contexts = [] ∧
  x.ownerHeap.promiseJobs = [] ∧ x.ownerHeap.waitTimeouts = [] ∧ x.ownerHeap.cleanupJobs = [] ∧
  x.ownerHeap.waiters = parked x.target x.index x.key x.cap

def post : Enqueue := ⟨x.target+1,.resolve x.realm x.cap .ok⟩
def launch : Enqueue := ⟨x.target+1,.generic (home x.realm (x.target+1)) (signal x.key)⟩
def source := sender x.target x.index x.key x.cap
def atIssue := removedHeap x.target x.index x.key x.cap
def sent := after x.target x.index x.key x.cap
def inbox := sharing x.ownerHeap x.sent.waiters
def picked := pop x.inbox x.target []
def result := settled x.realm (prepared x.realm x.picked) x.cap x.id .ok
def final := {x.result with contexts := []}

def ownerAt (n : Nat) : Heap :=
  if n ≤ 2 then x.ownerHeap
  else if n = 3 then sharing x.ownerHeap x.atIssue.waiters
  else if n ≤ 6 then x.inbox
  else if n = 7 then prepared x.realm x.picked
  else if n = 8 then x.result
  else x.final

def senderAt (n : Nat) : Heap :=
  if n ≤ 1 then x.source
  else if n = 2 then prepared (home x.realm (x.target+1)) x.source
  else if n = 3 then prepared (home x.realm (x.target+1)) x.atIssue
  else if n = 4 then prepared (home x.realm (x.target+1)) x.sent
  else if n ≤ 6 then x.sent
  else sharing x.sent x.final.waiters

def heap (n a : Nat) :=
  if a = x.target then x.ownerAt n else if a = x.target+1 then x.senderAt n else empty

def first : Delivery := ⟨0,2,4,5⟩
def second : Delivery := ⟨3,7,8,9⟩

/-- Positions 0 and 1 issue and begin the sender's generic job. At
position 3 the waiter has been removed and is about to be notified.
The mail arrives before the owner starts the resolving job at 6.
Only resolver delivery is required to follow the enqueue operation.
The other ordering choices here exhibit one allowed schedule. -/
def trace : Trace where
  clock _ := .zero
  issued i := if i = 0 then some x.launch else if i = 3 then some x.post else none
  begins i := if i = 1 then some first else if i = 6 then some second else none
  heap := x.heap
  evaluatingCode _ _ := False

theorem issued {i : Nat} {e : Enqueue} :
    x.trace.issued i = some e ↔ (i = 0 ∧ e = x.launch) ∨ (i = 3 ∧ e = x.post) := by
  by_cases first : i = 0
  · simp [trace,first,eq_comm]
  by_cases second : i = 3 <;> simp [trace,first,second,eq_comm]

theorem begins {n : Nat} {d : Delivery} :
    x.trace.begins n = some d ↔ (n = 1 ∧ d = first) ∨ (n = 6 ∧ d = second) := by
  by_cases early : n = 1
  · simp [trace,early,eq_comm]
  by_cases late : n = 6 <;> simp [trace,early,late,eq_comm]

theorem starts {n : Nat} {d : Delivery} {e : Enqueue} :
    x.trace.started n d e ↔ (n = 1 ∧ d = first ∧ e = x.launch) ∨
      (n = 6 ∧ d = second ∧ e = x.post) := by
  rw [Trace.started,x.begins,x.issued]
  simp only [first,second]
  grind

theorem projected (n a : Nat) (f : Job → Option α) (unused : f x.launch.job = none) :
    (x.trace.pending n a).filterMap f =
      if a = x.target ∧ 3 < n ∧ n ≤ 6 then (f x.post.job).toList else [] := by
  rw [Trace.pending,List.filterMap_filterMap]
  split
  · rename_i active
    obtain ⟨rfl,gt,le⟩ := active
    have choices : n = 4 ∨ n = 5 ∨ n = 6 := by omega
    have here : x.post.target = x.target := rfl
    rcases choices with rfl|rfl|rfl <;> cases eq : f x.post.job <;>
      simp [trace,Trace.launchedBefore,List.range_succ,first,second,here,eq]
  · rename_i off
    rw [List.filterMap_eq_nil_iff]
    intro i mem
    have lt := List.mem_range.mp mem
    cases posted : x.trace.issued i with
    | none => rfl
    | some e =>
      rcases (x.issued.mp posted) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [unused]
      · have absent : ¬ (x.post.target == a && !x.trace.launchedBefore n 3) = true := by
          by_cases same : x.target = a
          · have high : 6 < n := by omega
            have seen : x.trace.launchedBefore n 3 = true :=
              List.any_eq_true.mpr ⟨6,List.mem_range.mpr high,rfl⟩
            simp [seen]
          · simp [show x.post.target = x.target from rfl,same]
        simp at absent ⊢; grind

end Input
end Ecma262.Runtime.WaitDelivery
