module

public import Ecma262.Rounding
public import Ecma262.Runtime.AtomicsAudit.Stale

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

/-- The literal DoWait and HostEnqueueTimeoutJob domains. The former
uses an unrounded mathematical duration and the second samples UTC after
AddWaiter. A non-monotonic clock is unnecessary for the gaps below. -/
def oneTick : Number := .finite false ⟨1,by decide⟩

theorem one_tick :
    AtomicWait.realTimeout oneTick = some 1 ∧
    timeoutTime 0 (AtomicWait.realTimeout oneTick) Time.zero = some (some (Time.ofTicks 1)) ∧
    (Time.ofTicks 1).toNumber = oneTick ∧
    ((Time.ofTicks 1).toNumber.subtract (.ofInt 1)).lessThan .zero = some true :=
  ⟨rfl,rfl,by decide +kernel,by decide +kernel⟩

theorem negative_pre_epoch :
    timeoutTime (-1) (AtomicWait.realTimeout oneTick) Time.zero = none := by rfl

def advancing : Nat → Date.Time
  | 0 => ⟨0,by decide⟩
  | _ + 1 => ⟨1,by decide⟩

def fastClock : Host where
  clock := some advancing
  isolatedWaiters := true

theorem later_bad_delay (r : Realm) (h : Heap) (key : Waiters.Key) (cap : PromiseCapability)
    (clock : δ.host.clock = some advancing) (later : h.timeReads ≠ 0) :
    let waiter : Record := ⟨δ.host.agentSignifier,some cap,some (Time.ofTicks 1),.ok⟩
    ¬ ∃ stop out, Runs δ h (AtomicWait.enqueueAtomicsWaitAsyncTimeoutJob r key waiter) stop out := by
  intro waiter
  rw [host_domain clock (time := Time.ofTicks 1) (show waiter.timeoutTime = _ from rfl)]
  have utc : (advancing h.timeReads).val = 1 := by
    cases eq : h.timeReads with
    | zero => contradiction
    | succ => rfl
  simp only [utc,one_tick.2.2.2]
  simp

/-- An arbitrary successful AddWaiter on this stream has actually
advanced the clock. Even if contention permits the registration, there
is no successful waitAsync result on the matched path. -/
theorem deadline_gap {obj : ObjectId} {cap : PromiseCapability}
    (start : h.timeReads = 0) (value : Value) :
    ¬ AsyncResult (ecmaDispatch initial opts fastClock policy) r h final k cap obj
      (AtomicWait.realTimeout oneTick) value value := by
  simp only [AsyncResult,fast,ne_eq,not_true_eq_false,ite_false,one_tick.1,Option.some.injEq,
    Nat.one_ne_zero]
  rintro ⟨stop,d,after,last,⟨before,now,time,deadline,enqueue⟩,scheduled,_⟩
  obtain ⟨eq,rfl⟩ := (sampled time).2.2.2.2 advancing rfl
  rw [start] at eq
  cases eq
  have actual : some (some (Time.ofTicks 1)) = some d := deadline
  cases actual
  obtain ⟨_,_,_,_,_,_,post,_⟩ := effect enqueue
  have later : stop.timeReads ≠ 0 := by rw [post]; exact Nat.succ_ne_zero _
  exact later_bad_delay (δ := ecmaDispatch initial opts fastClock policy)
    r stop k cap rfl later ⟨_,_,(fin_iff rfl).mpr ⟨scheduled,rfl⟩⟩

theorem overflow (t : Time) (large : 2^2099 ≤ t.halves / 2) : t.toNumber = .inf false := by
  have pos : t.halves / 2 ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) large)
  have high : 2099 ≤ (t.halves / 2).log2 := (Nat.le_log2 pos).mpr large
  have limit := Nat.mul_le_mul_right (2^52) (show 2047 ≤ (t.halves / 2).log2 - 52 by omega)
  simp only [Time.toNumber]
  rw [dite_eq_right (Nat.not_lt_of_ge (Nat.le_trans limit (Nat.le_add_right _ _)))]

theorem overflow_delay (t : Time) (large : 2^2099 ≤ t.halves / 2) (now : Number) :
    (t.toNumber.subtract now).isFinite = false := by
  rw [overflow t large]
  cases now with
  | nan | finite => rfl
  | inf b => cases b <;> rfl

theorem Added.indefinite {dest : Destination} {d : Deadline}
    (added : Added δ h final k dest none d) : d = none := by
  obtain ⟨_,_,_,eq,_⟩ := added
  exact (Option.some.inj eq).symm

theorem no_infinite_block (isolated : δ.host.isolatedWaiters = true) :
    ¬ Blocking δ h final k none := by
  intro blocked
  obtain ⟨_,_,sleep,resumed,added,suspend,resume,_⟩ := blocked
  obtain rfl := added.indefinite
  rcases effect resume with notify|⟨_,_,_,timed⟩
  · obtain ⟨_,sl,asleep,_,cause⟩ := AtomicsAudit.isolated isolated notify
    have saved := AtomicsAudit.isolated isolated suspend
    change sleep.waiters = _ at saved
    rw [saved] at asleep
    simp only [State.suspendThisAgent,State.setSleep,State.modify,ite_true,Option.some.injEq] at asleep
    subst sl
    cases cause with | notification => contradiction
  · exact (resume_op timed).2 _ rfl

end Ecma262.Runtime.AtomicsAudit
