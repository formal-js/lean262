import Ecma262.Memory.Waiters

namespace Checks.Waiters

open Ecma262 Ecma262.Memory Ecma262.Memory.Waiters
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2200

theorem checked_key (block : Nat) :
    getWaiterList block 8 4 = some ⟨block,4⟩ ∧
    getWaiterList block 7 4 = none ∧ getWaiterList block 8 2 = none :=
  ⟨rfl,rfl,rfl⟩

theorem first_acquire (a : Agent) (k : Waiters.Key) (i : Nat) :
    Step a i false {} (.enter k) (({} : State).enterCriticalSection a i k) () false :=
  .enter rfl ⟨fun _ => by simp [State.owner,State.owners], rfl⟩ (by simp [State.Fresh])

theorem requirements {α} {op : Op α} {out : α} {s : State}
    (step : Step a i canBlock s op s' out emit) :
    match op with
    | .enter k => s.Free a k
    | .suspend .. => canBlock = true
    | _ => True := by
  cases step <;> first | assumption | trivial

theorem no_reentrancy {s : State} (held : s.Held a k) :
    ¬ Step a i canBlock s (.enter j) out () emit := by
  intro step
  have free : s.Free a j := requirements step
  exact free.1 k held.1

theorem no_concurrent_entry {s : State} (held : s.Held a k) :
    ¬ Step b i canBlock s (.enter k) out () emit := by
  intro step
  have free : s.Free b k := requirements step
  have bad := held.1.symm.trans free.2
  contradiction

theorem prefix_removal (s : State) (k : Waiters.Key) (count : Option Nat) :
    let (removed,rest) := s.removeWaiters k count
    removed ++ (rest.lists k).waiters = (s.lists k).waiters := by
  simp [State.removeWaiters,State.setWaiters,State.modify]

theorem remove_all (s : State) (k : Waiters.Key) :
    (s.removeWaiters k none).1 = (s.lists k).waiters ∧
    ((s.removeWaiters k none).2.lists k).waiters = [] := by
  simp [State.removeWaiters,State.setWaiters,State.modify]

theorem infinity_never_expires (now : Int) : ¬Deadline.due none now := by
  exact fun h => h

def quarter : Fraction where
  bitAt i := i == 0
  nonzero := true
  positive := by simp
  canonical i := ⟨i+1,Nat.le_succ _,by simp⟩

theorem rounds_at_smallest_midpoint :
    Time.toNumber {halves := 1} = Number.zero ∧
    Time.toNumber {halves := 1, fraction := quarter} = .finite false 1 ∧
    Time.toNumber {halves := 3} = .finite false 2 := by decide +kernel

theorem exact_deadline :
    timeoutTime 10 (some 1) Time.zero = some (some (Time.ofTicks (10 * Number.scale + 1))) ∧
    timeoutTime 10 none Time.zero = some none := by
  exact ⟨rfl,rfl⟩

theorem no_early_timeout (sl : Sleeping) (notDue : ¬Deadline.due sl.record.timeoutTime now) :
    ¬Wake sl (some now) := by
  intro wake
  cases wake with | timeout _ due => exact notDue due

def loc : Waiters.Key := ⟨1,8⟩
def sleeper : Record := ⟨0,none,some Time.zero,.ok⟩
def held : State := ({} : State).enterCriticalSection 0 0 loc
def registered := held.addWaiter loc sleeper
def asleep := registered.suspendThisAgent 0 0 loc sleeper

theorem add : Step 0 0 true held (.add loc sleeper) registered () false :=
  .add ⟨rfl,rfl⟩ (by simp [held,State.enterCriticalSection])

theorem suspend : Step 0 0 true registered (.suspend loc sleeper) asleep () true :=
  .suspend ⟨rfl,rfl⟩ rfl (.head _) rfl rfl rfl
    (by simp [State.Fresh,registered,State.addWaiter,State.setWaiters,held,State.enterCriticalSection])

theorem cannot_block : ¬Step 0 0 false registered (.suspend loc sleeper) out () emit := by
  intro step
  have bad : false = true := requirements step
  contradiction

theorem asleep_free (a : Agent) : asleep.Free a loc := by
  refine ⟨?_,rfl⟩
  intro k
  by_cases hk : k = loc <;> simp [hk,asleep,State.suspendThisAgent,State.setSleep,State.leaveCriticalSection,registered,
    State.addWaiter,State.setWaiters,held,State.enterCriticalSection,State.owner,State.owners,State.modify]

theorem asleep_fresh (a i : Nat) (after : a = 0 → 0 < i) : asleep.Fresh a i := by
  change ∀ e ∈ [Sync.mk 0 0], e.agent = a → e.index < i
  simpa [eq_comm] using after

/-- A literal reading of the pinned synchronous timeout branch. The
algorithm re-enters the section but never removes the record or overwrites
its initial result. This exhibits the mismatch with the Atomics.wait prose. -/
theorem sync_timeout_discrepancy :
    Step 0 1 true asleep (.resume loc sleeper (some 0)) (asleep.resume 0 1 loc) .ok true ∧
    ((asleep.resume 0 1 loc).lists loc).waiters = [sleeper] := by
  refine ⟨?_,rfl⟩
  exact .resume (sl := ⟨loc,sleeper,false⟩) rfl rfl rfl
    (.timeout rfl (.inr ⟨rfl,rfl⟩)) (asleep_free _) (asleep_fresh _ _ (by decide))

def notifier := asleep.enterCriticalSection 1 4 loc
def removed := (notifier.removeWaiters loc (some 1)).2
def signalled := (removed.popNotification loc).setSleep 0 (some ⟨loc,sleeper,true⟩)
def released := signalled.leaveCriticalSection 1 5 loc

theorem notify_between_release_and_resume : Interleave 0 asleep released := by
  refine .next (a := 1) (i := 4) (canBlock := false) (op := .enter loc)
    (by decide) trivial (.enter rfl (asleep_free _) (asleep_fresh _ _ (by decide))) ?_
  refine .next (a := 1) (i := 5) (canBlock := false) (op := .removeMany loc (some 1))
    (by decide) trivial (.removeMany ⟨rfl,rfl⟩ rfl) ?_
  refine .next (a := 1) (i := 5) (canBlock := false) (op := .notify loc sleeper)
    (by decide) trivial (.wake (sl := ⟨loc,sleeper,false⟩) (rest := [])
      ⟨rfl,rfl⟩ rfl rfl rfl rfl rfl rfl) ?_
  refine .next (a := 1) (i := 5) (canBlock := false) (op := .leave loc)
    (by decide) trivial (.leave ⟨rfl,rfl⟩ rfl ?_) .refl
  change ∀ e ∈ [Sync.mk 0 0,Sync.mk 1 4], e.agent = 1 → e.index < 5
  simp

theorem notified_resume :
    Step 0 1 true released (.resume loc sleeper none) (released.resume 0 1 loc) .ok true ∧
    ((released.resume 0 1 loc).lists loc).waiters = [] ∧
    (released.resume 0 1 loc).edges = [(⟨0,0⟩,⟨1,4⟩),(⟨1,5⟩,⟨0,1⟩)] := by
  refine ⟨.resume (sl := ⟨loc,sleeper,true⟩) rfl rfl rfl (.notification rfl) ?_ ?_,rfl,rfl⟩
  · refine ⟨?_,rfl⟩
    intro k
    have free := (asleep_free 0).1 k
    change State.modify (State.modify asleep.owner loc (some 1)) loc none k ≠ some 0
    simp only [State.modify]
    split <;> simp_all
  · change ∀ e ∈ [Sync.mk 0 0,Sync.mk 1 4,Sync.mk 1 5], e.agent = 0 → e.index < 1
    simp

def cap : Runtime.PromiseCapability := ⟨⟨10⟩,⟨11⟩,⟨12⟩⟩
def asyncRecord : Record := ⟨0,some cap,some Time.zero,.ok⟩
def asyncHeld := held.addWaiter loc asyncRecord
def timed := asyncHeld.expire loc asyncRecord

theorem async_timeout :
    Step 0 0 false asyncHeld (.expire loc asyncRecord 0) timed
      {asyncRecord with result := .timedOut} false ∧
    (timed.lists loc).waiters = [] ∧
    Step 0 0 false timed (.notify loc {asyncRecord with result := .timedOut})
      (timed.popNotification loc) (.resolve cap .timedOut) false := by
  refine ⟨.expire (cap := cap) ⟨rfl,rfl⟩ rfl (.head _) rfl rfl (.inr ⟨rfl,rfl⟩), rfl, ?_⟩
  exact .resolve (rest := []) ⟨rfl,rfl⟩ rfl rfl rfl

def other := (asyncHeld.leaveCriticalSection 0 0 loc).enterCriticalSection 1 0 loc
def selected := (other.removeWaiters loc none).2
def queued := (selected.popNotification loc).enqueue 0 cap .ok

theorem remote_notify :
    Step 1 1 false other (.removeMany loc none) selected [asyncRecord] false ∧
    Step 1 1 false selected (.notify loc asyncRecord) queued (.enqueue 0 cap .ok) false ∧
    queued.jobs 0 = [(cap,.ok)] ∧ queued.jobs 1 = [] :=
  ⟨.removeMany ⟨rfl,rfl⟩ rfl,
    .enqueue (rest := []) ⟨rfl,rfl⟩ rfl rfl (by decide), rfl, rfl⟩

theorem timeout_after_remote_notify :
    let s := (queued.leaveCriticalSection 1 1 loc).enterCriticalSection 0 1 loc
    Step 0 2 false s (.contains loc asyncRecord) s false false :=
  .absent ⟨rfl,rfl⟩ (fun h => by cases h)

theorem generic_jobs_unordered (first last : Runtime.PromiseCapability × Waiters.Result) :
    let s : State := {jobs := fun _ => [first,last]}
    Step 0 0 false s .dequeue {s with jobs := State.modify s.jobs 0 [first]} last false :=
  .dequeue (before := [first]) (after := []) rfl (fun _ => by simp [State.owner,State.owners]) rfl

end Checks.Waiters
