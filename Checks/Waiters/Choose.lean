import Ecma262.Memory.Waiters.Choose
import Checks.Waiters

namespace Checks.Waiters.Choose
open Ecma262 Ecma262.Memory Ecma262.Memory.Waiters

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2200

/-- Erase just the certificate to compare the actual executable choice
with the independently constructed states of the transition examples. -/
private def observe (a i : Nat) (canBlock : Bool) (s : State) (op : Op α) :
    Except ChooseFailure (State × α × Bool) :=
  (choose a i canBlock s op).map fun c => (c.next,c.out,c.emit)

theorem start_wait :
    observe 0 0 true {} (.enter loc) = .ok (held,(),false) ∧
    observe 0 0 true held (.add loc sleeper) = .ok (registered,(),false) ∧
    observe 0 0 true registered (.contains loc sleeper) = .ok (registered,true,false) ∧
    observe 0 0 true registered (.suspend loc sleeper) = .ok (asleep,(),true) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem raw_remove :
    observe 0 0 true registered (.remove loc sleeper) =
      .ok (registered.removeWaiter loc sleeper,(),false) ∧
    @decide _ (decProtocol 0 (.remove loc sleeper)) = false := ⟨rfl,rfl⟩

theorem notify_sleeper :
    observe 1 4 false asleep (.enter loc) = .ok (notifier,(),true) ∧
    observe 1 5 false notifier (.removeMany loc (some 1)) = .ok (removed,[sleeper],false) ∧
    observe 1 5 false removed (.notify loc sleeper) = .ok (signalled,.wake,false) ∧
    observe 1 5 false signalled (.leave loc) = .ok (released,(),true) ∧
    observe 0 1 true released (.resume loc sleeper none) = .ok (released.resume 0 1 loc,.ok,true) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The pinned synchronous timeout rule reenters with the original
result. Choosing a Step must not silently substitute .timedOut here. -/
theorem literal_resume :
    observe 0 1 true asleep (.resume loc sleeper (some 0)) = .ok (asleep.resume 0 1 loc,.ok,true) ∧
    observe 0 1 true asleep (.resume loc sleeper none) = .error (.rejected .invalidWake) ∧
    observe 0 1 true released (.resume loc sleeper (some 0)) = .error (.rejected .invalidWake) :=
  ⟨rfl,rfl,rfl⟩

theorem local_async :
    let expired := {asyncRecord with result := Waiters.Result.timedOut}
    observe 0 0 false asyncHeld (.expire loc asyncRecord 0) = .ok (timed,expired,false) ∧
    observe 0 0 false timed (.notify loc expired) =
      .ok (timed.popNotification loc,.resolve cap .timedOut,false) ∧
    observe 0 0 false timed (.notify loc asyncRecord) =
      .error (.rejected .outOfOrderNotification) :=
  ⟨rfl,rfl,rfl⟩

theorem remote_async :
    observe 1 1 false other (.removeMany loc none) = .ok (selected,[asyncRecord],false) ∧
    observe 1 1 false selected (.notify loc asyncRecord) =
      .ok (queued,.enqueue 0 cap .ok,false) ∧
    observe 0 1 false queued .dequeue =
      .ok ({queued with jobs := State.modify queued.jobs 0 []},(cap,.ok),false) ∧
    observe 1 1 false queued .dequeue = .error (.rejected .sectionStillOwned) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem dequeue_first (first second : Runtime.PromiseCapability × Waiters.Result) :
    let s : State := {jobs := fun _ => [first,second]}
    observe 0 0 false s .dequeue = .ok ({s with jobs := State.modify s.jobs 0 [second]},first,false) :=
  rfl

theorem refused :
    observe 0 0 true held (.enter ⟨4,0⟩) = .error (.rejected .sectionUnavailable) ∧
    observe 1 0 true held (.enter loc) = .error (.rejected .sectionUnavailable) ∧
    observe 1 0 true held (.leave loc) = .error (.rejected .sectionNotHeld) ∧
    observe 0 0 true registered (.add loc {sleeper with timeoutTime := none}) =
      .error (.rejected .duplicateSignature) ∧
    observe 0 0 false registered (.suspend loc sleeper) = .error (.rejected .blockingForbidden) ∧
    observe 1 5 false removed (.leave loc) = .error (.rejected .notificationsPending) ∧
    observe 1 4 false signalled (.leave loc) = .error (.rejected .staleEventIndex) ∧
    observe 0 0 true {} .dequeue = .error (.rejected .emptyJobQueue) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem membership_checks_deadline :
    observe 0 0 false asyncHeld (.contains loc {asyncRecord with timeoutTime := none}) =
      .ok (asyncHeld,false,false) ∧
    observe 0 0 false asyncHeld (.contains loc {asyncRecord with timeoutTime := some ⟨1,.zero⟩}) =
      .ok (asyncHeld,false,false) ∧
    observe 0 0 false asyncHeld (.contains loc {asyncRecord with result := .timedOut}) =
      .ok (asyncHeld,false,false) :=
  ⟨rfl,rfl,rfl⟩

def fine : Record := {asyncRecord with timeoutTime := some ⟨0,quarter⟩}

theorem fraction_distinctions :
    let s := held.addWaiter loc fine
    observe 0 0 false s (.contains loc asyncRecord) = .ok (s,false,false) ∧
    observe 0 0 false asyncHeld (.contains loc fine) = .ok (asyncHeld,false,false) ∧
    observe 0 0 false s (.expire loc fine 0) = .error (.rejected .deadlineNotReached) ∧
    observe 0 0 false s (.contains loc fine) = .error .fractionEquality ∧
    Step 0 0 false s (.contains loc fine) s true false :=
  ⟨rfl,rfl,rfl,rfl,.present ⟨rfl,rfl⟩ (.head _)⟩

theorem protocol_limits :
    @decide _ (decProtocol 0 (.add loc asyncRecord)) = true ∧
    @decide _ (decProtocol 1 (.add loc asyncRecord)) = false ∧
    @decide _ (decProtocol 0 (.add loc {asyncRecord with result := .timedOut})) = false ∧
    @decide _ (decProtocol 0 (.expire loc asyncRecord 8640000000000000)) = true ∧
    @decide _ (decProtocol 0 (.expire loc asyncRecord 8640000000000001)) = false ∧
    @decide _ (decProtocol 0 (.resume loc sleeper (some (-8640000000000001)))) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Checks.Waiters.Choose
