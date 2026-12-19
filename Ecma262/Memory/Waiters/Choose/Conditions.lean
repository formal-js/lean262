module

public import Ecma262.Memory.Waiters.Choose.Compare

@[expose] public section

namespace Ecma262.Memory.Waiters

inductive Precondition where
  | agentAsleep
  | sectionUnavailable
  | sectionNotHeld
  | staleEventIndex
  | notificationsPending
  | duplicateSignature
  | waiterMissing
  | wrongCreator
  | notAsynchronous
  | notBlocking
  | deadlineNotReached
  | noPendingNotification
  | outOfOrderNotification
  | noSleeper
  | wrongSleepKey
  | wrongSleeper
  | alreadyNotified
  | blockingForbidden
  | invalidWake
  | sectionStillOwned
  | emptyJobQueue
  deriving Repr, DecidableEq

inductive ChooseFailure where
  | rejected (reason : Precondition)
  | fractionEquality
  deriving Repr, DecidableEq

structure Chosen (a : Agent) (i : Nat) (canBlock : Bool) (s : State) (op : Op α) where
  next : State
  out : α
  emit : Bool
  step : Step a i canBlock s op next out emit

namespace Choose

/-- Necessary conditions are independent of which successor was chosen.
In particular dequeue only requires existence of a job. -/
def needs (a : Agent) (i : Nat) (canBlock : Bool) (s : State) : Op α → Prop
  | .enter k => s.sleeping a = none ∧ s.Free a k ∧ s.Fresh a i
  | .leave k => s.Held a k ∧ s.pending k = [] ∧ s.Fresh a i
  | .add k w => s.Held a k ∧ ∀ x ∈ (s.lists k).waiters, x.signature ≠ w.signature
  | .remove k w => s.Held a k ∧ w ∈ (s.lists k).waiters
  | .removeMany k _ => s.Held a k ∧ s.pending k = []
  | .contains k _ => s.Held a k
  | .expire k w now =>
    s.Held a k ∧ s.pending k = [] ∧ w.agent = a ∧ w.capability ≠ none ∧
      Deadline.due w.timeoutTime now ∧ w ∈ (s.lists k).waiters
  | .notify k w =>
    s.Held a k ∧ (∃ rest, s.pending k = w :: rest) ∧
    (w.capability = none →
      ∃ sl, s.sleeping w.agent = some sl ∧ sl.key = k ∧ sl.record = w ∧ sl.notified = false)
  | .suspend k w =>
    s.Held a k ∧ s.pending k = [] ∧ w.agent = a ∧ w.capability = none ∧
      canBlock = true ∧ s.Fresh a i ∧ w ∈ (s.lists k).waiters
  | .resume k w now =>
    s.Free a k ∧ s.Fresh a i ∧
      ∃ sl, s.sleeping a = some sl ∧ sl.key = k ∧ sl.record = w ∧ Wake sl now
  | .dequeue => s.sleeping a = none ∧ (∀ k, s.owner k ≠ some a) ∧ s.jobs a ≠ []

theorem necessary {op : Op α} (step : Step a i canBlock s op next out emit) :
    needs a i canBlock s op := by
  cases step
  case enter ready free fresh => exact ⟨ready,free,fresh⟩
  case leave held clear fresh => exact ⟨held,clear,fresh⟩
  case add held unique => exact ⟨held,unique⟩
  case remove held member => exact ⟨held,member⟩
  case removeMany held clear => exact ⟨held,clear⟩
  case present held _ | absent held _ => exact held
  case expire held clear member creator async due =>
    exact ⟨held,clear,creator,by rw [async]; simp,due,member⟩
  case wake held first _ asleep key same waiting =>
    exact ⟨held,⟨_,first⟩,fun _ => ⟨_,asleep,key,same,waiting⟩⟩
  case resolve held first async _ | enqueue held first async _ =>
    exact ⟨held,⟨_,first⟩,by rw [async]; simp⟩
  case suspend held clear member creator blocking allowed fresh =>
    exact ⟨held,clear,creator,blocking,allowed,fresh,member⟩
  case resume asleep key same cause free fresh =>
    exact ⟨free,fresh,_,asleep,key,same,cause⟩
  case dequeue ready free job => exact ⟨ready,free,by rw [job]; simp⟩

/-- Refusals exclude every transition of this operation. An undecided
real comparison instead carries evidence of a nonintegral deadline. -/
inductive Issue (required covered : Prop) where
  | rejected (why : Precondition) (no : ¬required)
  | fractionEquality (outside : ¬covered)

variable {request known p : Prop}

def demand (why : Precondition) (p : Prop) (necessary : request → p)
    (test : Decidable p := by infer_instance) :
    Except (Issue request known) (PLift p) :=
  match test with
  | .isTrue h => .ok ⟨h⟩
  | .isFalse h => .error (.rejected why (fun req => h (necessary req)))

def needTest (why : Precondition) (check : Test known p) (necessary : request → p) :
    Except (Issue request known) (PLift p) :=
  match check with
  | .decided test => demand why p necessary test
  | .unknown outside => .error (.fractionEquality outside)

def first (xs : List Record) (w : Record)
    (necessary : request → ∃ rest, xs = w :: rest) :
    Except (Issue request (integral w.timeoutTime)) {rest : List Record // xs = w :: rest} := do
  match h : xs with
  | [] =>
    throw (.rejected .noPendingNotification (by
      intro req
      obtain ⟨tail,eq⟩ := necessary req
      rw [h] at eq
      contradiction))
  | x::rest =>
    let ⟨same⟩ ← needTest .outOfOrderNotification (recordTest w x) (by
      intro req
      obtain ⟨tail,eq⟩ := necessary req
      rw [h] at eq
      exact (List.cons.inj eq).1.symm)
    return ⟨rest,by rw [h,same]⟩

/-- Both wake and resume must find the same sleeping record, at the
same location. Their final required wake conditions differ. -/
def sleeper (s : State) (a : Agent) (k : Key) (w : Record)
    (predicate : Sleeping → Prop) (why : Precondition)
    (test : ∀ sl, Decidable (predicate sl))
    (necessary : request → ∃ sl, s.sleeping a = some sl ∧ sl.key = k ∧ sl.record = w ∧ predicate sl) :
    Except (Issue request (integral w.timeoutTime))
      {sl : Sleeping // s.sleeping a = some sl ∧ sl.key = k ∧ sl.record = w ∧ predicate sl} := do
  match h : s.sleeping a with
  | none =>
    throw (.rejected .noSleeper (by
      intro req
      obtain ⟨_,eq,_⟩ := necessary req
      rw [h] at eq
      contradiction))
  | some sl =>
    have fixed : request → sl.key = k ∧ sl.record = w ∧ predicate sl := by
      intro req
      obtain ⟨_,eq,all⟩ := necessary req
      rw [h] at eq
      cases eq
      exact all
    let ⟨key⟩ ← demand .wrongSleepKey (sl.key = k) (fun req => (fixed req).1)
    let ⟨cause⟩ ← demand why (predicate sl) (fun req => (fixed req).2.2) (test sl)
    let ⟨eq⟩ ← needTest .wrongSleeper (recordTest w sl.record) (fun req => (fixed req).2.1.symm)
    return ⟨sl,h,key,eq.symm,cause⟩

end Choose
end Ecma262.Memory.Waiters
