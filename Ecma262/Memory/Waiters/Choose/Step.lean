module

public import Ecma262.Memory.Waiters.Choose.Conditions

@[expose] public section

namespace Ecma262.Memory.Waiters.Choose

abbrev Attempt (a : Agent) (i : Nat) (canBlock : Bool) (s : State) (op : Op α) :=
  Except (Issue (needs a i canBlock s op) (covered op)) (Chosen a i canBlock s op)

variable (a : Agent) (i : Nat) (canBlock : Bool) (s : State)

def enter (k : Key) : Attempt a i canBlock s (.enter k) := do
  let ⟨ready⟩ ← demand .agentAsleep (s.sleeping a = none) (fun req => req.1) (absent _)
  let ⟨free⟩ ← demand .sectionUnavailable (s.Free a k) (fun req => req.2.1) (s.decFree a k)
  let ⟨event⟩ ← demand .staleEventIndex (s.Fresh a i) (fun req => req.2.2) (fresh s a i)
  return ⟨_,_,_,.enter ready free event⟩

def leave (k : Key) : Attempt a i canBlock s (.leave k) := do
  let ⟨owned⟩ ← demand .sectionNotHeld (s.Held a k) (fun req => req.1) (held s a k)
  let ⟨done⟩ ← demand .notificationsPending (s.pending k = []) (fun req => req.2.1) (empty _)
  let ⟨event⟩ ← demand .staleEventIndex (s.Fresh a i) (fun req => req.2.2) (fresh s a i)
  return ⟨_,_,_,.leave owned done event⟩

def add (k : Key) (w : Record) : Attempt a i canBlock s (.add k w) := do
  let ⟨owned⟩ ← demand .sectionNotHeld (s.Held a k) (fun req => req.1) (held s a k)
  let ⟨unique⟩ ← demand .duplicateSignature
    (∀ prior ∈ (s.lists k).waiters, prior.signature ≠ w.signature) (fun req => req.2)
  return ⟨_,_,_,.add owned unique⟩

def remove (k : Key) (w : Record) : Attempt a i canBlock s (.remove k w) := do
  let ⟨owned⟩ ← demand .sectionNotHeld (s.Held a k) (fun req => req.1) (held s a k)
  let ⟨present⟩ ← needTest .waiterMissing (member w (s.lists k).waiters) (fun req => req.2)
  return ⟨_,_,_,.remove owned present⟩

def removeMany (k : Key) (count : Option Nat) : Attempt a i canBlock s (.removeMany k count) := do
  let ⟨owned⟩ ← demand .sectionNotHeld (s.Held a k) (fun req => req.1) (held s a k)
  let ⟨clear⟩ ← demand .notificationsPending (s.pending k = []) (fun req => req.2) (empty _)
  return ⟨_,_,_,.removeMany owned clear⟩

def contains (k : Key) (w : Record) : Attempt a i canBlock s (.contains k w) := do
  let ⟨owned⟩ ← demand .sectionNotHeld (s.Held a k) (fun req => req) (held s a k)
  match member w (s.lists k).waiters with
  | .decided (.isTrue present) => return ⟨_,_,_,.present owned present⟩
  | .decided (.isFalse absent) => return ⟨_,_,_,.absent owned absent⟩
  | .unknown h => throw (.fractionEquality h)

def expire (k : Key) (w : Record) (now : Int) : Attempt a i canBlock s (.expire k w now) := do
  let ⟨owned⟩ ← demand .sectionNotHeld (s.Held a k) (fun req => req.1) (held s a k)
  let ⟨clear⟩ ← demand .notificationsPending (s.pending k = []) (fun req => req.2.1) (empty _)
  let ⟨creator⟩ ← demand .wrongCreator (w.agent = a) (fun req => req.2.2.1)
  match async : w.capability with
  | none => throw (.rejected .notAsynchronous (fun req => req.2.2.2.1 async))
  | some _ =>
    let ⟨time⟩ ← demand .deadlineNotReached (Deadline.due w.timeoutTime now)
      (fun req => req.2.2.2.2.1) (due _ _)
    let ⟨present⟩ ← needTest .waiterMissing (member w (s.lists k).waiters)
      (fun req => req.2.2.2.2.2)
    return ⟨_,_,_,.expire owned clear present creator async time⟩

def notify (k : Key) (w : Record) : Attempt a i canBlock s (.notify k w) := do
  let ⟨owned⟩ ← demand .sectionNotHeld (s.Held a k) (fun req => req.1) (held s a k)
  let ⟨_,front⟩ ← first (s.pending k) w (fun req => req.2.1)
  match method : w.capability with
  | some _ =>
    if localAgent : w.agent = a then
      return ⟨_,_,_,.resolve owned front method localAgent⟩
    else
      return ⟨_,_,_,.enqueue owned front method localAgent⟩
  | none =>
    let ⟨_,asleep,key,same,waiting⟩ ← sleeper s w.agent k w
      (fun sl => sl.notified = false) .alreadyNotified (fun _ => inferInstance)
      (fun req => req.2.2 method)
    return ⟨_,_,_,.wake owned front method asleep key same waiting⟩

def suspend (k : Key) (w : Record) : Attempt a i canBlock s (.suspend k w) := do
  let ⟨owned⟩ ← demand .sectionNotHeld (s.Held a k) (fun req => req.1) (held s a k)
  let ⟨clear⟩ ← demand .notificationsPending (s.pending k = []) (fun req => req.2.1) (empty _)
  let ⟨creator⟩ ← demand .wrongCreator (w.agent = a) (fun req => req.2.2.1)
  let ⟨blocking⟩ ← demand .notBlocking (w.capability = none) (fun req => req.2.2.2.1) (absent _)
  let ⟨allowed⟩ ← demand .blockingForbidden (canBlock = true) (fun req => req.2.2.2.2.1)
  let ⟨event⟩ ← demand .staleEventIndex (s.Fresh a i) (fun req => req.2.2.2.2.2.1) (fresh s a i)
  let ⟨present⟩ ← needTest .waiterMissing (member w (s.lists k).waiters) (fun req => req.2.2.2.2.2.2)
  return ⟨_,_,_,.suspend owned clear present creator blocking allowed event⟩

def resume (k : Key) (w : Record) (now : Option Int) : Attempt a i canBlock s (.resume k w now) := do
  let ⟨free⟩ ← demand .sectionUnavailable (s.Free a k) (fun req => req.1) (s.decFree a k)
  let ⟨event⟩ ← demand .staleEventIndex (s.Fresh a i) (fun req => req.2.1) (fresh s a i)
  let ⟨_,asleep,key,same,cause⟩ ← sleeper s a k w (fun sl => Wake sl now)
    .invalidWake (fun sl => wake sl now) (fun req => req.2.2)
  return ⟨_,_,_,.resume asleep key same cause free event⟩

/-- The specification allows any pending job of this agent. Choosing the
head gives one witness and places no restriction on the Step relation. -/
def dequeue : Attempt a i canBlock s .dequeue := do
  let ⟨ready⟩ ← demand .agentAsleep (s.sleeping a = none) (fun req => req.1) (absent _)
  let ⟨idle⟩ ← demand .sectionStillOwned (∀ k, s.owner k ≠ some a) (fun req => req.2.1) (s.decIdle a)
  match queue : s.jobs a with
  | [] => throw (.rejected .emptyJobQueue (fun req => req.2.2 queue))
  | job::rest => return ⟨_,_,_,.dequeue (before := []) (after := rest) (chosen := job) ready idle queue⟩

def attempt : (op : Op α) → Attempt a i canBlock s op
  | .enter k => enter a i canBlock s k
  | .leave k => leave a i canBlock s k
  | .add k w => add a i canBlock s k w
  | .remove k w => remove a i canBlock s k w
  | .removeMany k n => removeMany a i canBlock s k n
  | .contains k w => contains a i canBlock s k w
  | .expire k w now => expire a i canBlock s k w now
  | .notify k w => notify a i canBlock s k w
  | .suspend k w => suspend a i canBlock s k w
  | .resume k w now => resume a i canBlock s k w now
  | .dequeue => dequeue a i canBlock s

end Ecma262.Memory.Waiters.Choose
