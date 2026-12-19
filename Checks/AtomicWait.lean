import Ecma262.Runtime.AtomicWait

namespace Checks.AtomicWait
open Ecma262 Ecma262.Runtime Ecma262.Runtime.AtomicWait
open Ecma262.Memory
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

theorem timeout_edges (m : Magnitude) :
    realTimeout .nan = none ∧ realTimeout (.inf false) = none ∧
    realTimeout (.inf true) = some 0 ∧ realTimeout (.finite true m) = some 0 ∧
    realTimeout (.finite false 1) = some 1 := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem positive_not_immediate (m : Magnitude) (pos : m ≠ 0) :
    realTimeout (.finite false m) ≠ some 0 := by
  exact fun h => Nat.ne_of_gt (Number.ticks_positive m pos) (Option.some.inj h)

theorem count_edges (r : Realm) :
    count r .undefined = .done none ∧ count r (.number (.inf false)) = .done none ∧
    count r (.number (.inf true)) = .done (some 0) ∧
    count r (.number .nan) = .done (some 0) ∧
    count r (.number (.unaryMinus .one)) = .done (some 0) := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem signed_expected (r : Realm) :
    expected r .i32 (.number (.ofInt 4294967295)) = .done (.number (.ofInt (-1))) ∧
    expected r .i64 (.bigint 18446744073709551615) = .done (.bigint (-1)) ∧
    expected r .i64 (.number .zero) = .raise .typeError ∧
    expected r .i32 (.bigint 0) = .raise .typeError := ⟨rfl,rfl,rfl,rfl⟩

theorem bad_receiver (r : Realm) :
    atomicWait r [] = .raise .typeError ∧
    atomicWaitAsync r [] = .raise .typeError ∧
    atomicNotify r [] = .raise .typeError := ⟨rfl,rfl,rfl⟩

def view (b : ObjectId) : Cell :=
  {base := Ordinary.create none, typedArray := some ⟨b,.i32,0,some 4,some 1⟩}

def buffer (d : DataBlock) : Cell :=
  {base := Ordinary.create none, buffer := some {data := some d, byteLength := 4}}

def localBlock : DataBlock := .localBytes [0,0,0,0]

theorem wait_shared_before_index (δ : Dispatch) (r : Realm) (h : Heap) (ta b : ObjectId)
    (obj : h.objects ta = some (view b)) (mem : h.objects b = some (buffer localBlock)) :
    Runs δ h (atomicWait r [.object ta,.number .one]) h (.error (.fault .typeError)) := by
  refine .step (.read obj) (.step (.read mem) (.step .resolve ?_))
  refine .step (.read mem) (.step .resolve ?_)
  exact .step (.read mem) (.step .resolve .done)

theorem notify_index_before_shared (δ : Dispatch) (r : Realm) (h : Heap) (ta b : ObjectId)
    (obj : h.objects ta = some (view b)) (mem : h.objects b = some (buffer localBlock)) :
    Runs δ h (atomicNotify r [.object ta,.number .one]) h (.error (.fault .rangeError)) := by
  refine .step (.read obj) (.step (.read mem) (.step .resolve ?_))
  exact .step (.read mem) (.step .resolve .done)

theorem notify_count_before_shared (δ : Dispatch) (r : Realm) (h : Heap) (ta b : ObjectId)
    (obj : h.objects ta = some (view b)) (mem : h.objects b = some (buffer localBlock)) :
    Runs δ h (atomicNotify r [.object ta,.undefined,.bigint 1]) h (.error (.fault .typeError)) := by
  refine .step (.read obj) (.step (.read mem) (.step .resolve ?_))
  exact .step (.read mem) (.step .resolve .done)

theorem notify_unshared (δ : Dispatch) (r : Realm) (h : Heap) (ta b : ObjectId)
    (obj : h.objects ta = some (view b)) (mem : h.objects b = some (buffer localBlock)) :
    Runs δ h (atomicNotify r [.object ta]) h (.ok (.number .zero)) := by
  refine .step (.read obj) (.step (.read mem) (.step .resolve ?_))
  refine .step (.read mem) (.step .resolve ?_)
  exact .step (.read mem) (.step .resolve .done)

def empty : Waiters.State := {}
def loc : Waiters.Key := ⟨0,0⟩
def acquired (a : Nat) := empty.enterCriticalSection a 0 loc

theorem read_zero :
    typedValue (Buffer.rawBytesToNumeric .i32 [0,0,0,0] true rfl) = .number .zero := by decide +kernel

theorem one_expected (r : Realm) :
    expected r .i32 (.number .one) = .done (.number (.ofInt 1)) := by rfl

def bigView (b : ObjectId) : Cell :=
  {base := Ordinary.create none, typedArray := some ⟨b,.i64,0,some 8,some 1⟩}

def bigBuffer : Cell :=
  {base := Ordinary.create none, buffer := some {data := some (.shared 0 8), byteLength := 8}}

theorem mismatch_before_zero (δ : Dispatch) (r : Realm) (h : Heap) (ta b : ObjectId)
    (obj : h.objects ta = some (bigView b)) (mem : h.objects b = some bigBuffer) :
    Runs {δ with host := {δ.host with agentCanSuspend := true, agent := {}}}
      {h with waiters := empty, memoryEvents := []}
      (atomicWait r [.object ta,.undefined,.bigint 1,.number .zero])
      {h with
        waiters := (acquired δ.host.agentSignifier).leaveCriticalSection δ.host.agentSignifier 1 loc
        memoryEvents := [⟨.read ⟨0,0,8⟩ true true,[0,0,0,0,0,0,0,0]⟩,⟨.synchronize,[]⟩]}
      (.ok (.string (lit "not-equal"))) := by
  refine .step (.read obj) (.step (.read mem) (.step .resolve ?_))
  refine .step (.read mem) (.step .resolve ?_)
  refine .step (.read mem) (.step .resolve ?_)
  refine .step .agentCanSuspend (.step (.read mem) (.step .resolve (.step .resolve ?_)))
  refine .step (.waiter (.localStep trivial) (.enter rfl ⟨fun _ => by simp [empty,Waiters.State.owner,Waiters.State.owners],rfl⟩
    (fun _ h => by cases h))) ?_
  refine .step (.read mem) (.step .resolve (.step .resolve ?_))
  refine .step (.recordRead (chosen := [0,0,0,0,0,0,0,0]) rfl) (.step .agent ?_)
  have fresh : (acquired δ.host.agentSignifier).Fresh δ.host.agentSignifier 1 :=
    fun _ mem => by cases mem
  refine .step (.waiter (.localStep trivial) (.leave ⟨rfl,rfl⟩ rfl fresh)) ?_
  exact .done

theorem cannot_suspend (δ : Dispatch) (r : Realm) (h : Heap) (ta b : ObjectId)
    (obj : h.objects ta = some (view b)) (mem : h.objects b = some (buffer (.shared 0 4))) :
    Runs {δ with host := {δ.host with agentCanSuspend := false}} h
      (atomicWait r [.object ta]) h (.error (.fault .typeError)) := by
  refine .step (.read obj) (.step (.read mem) (.step .resolve ?_))
  refine .step (.read mem) (.step .resolve ?_)
  exact .step (.read mem) (.step .resolve (.step .agentCanSuspend .done))

theorem async_zero_immediate (r : Realm) (k : Waiters.Key) (cap : PromiseCapability)
    (obj : ObjectId) (v : Value) :
    waitInSection r k (.promise cap obj) (some 0) v v =
    (do
      AtomicWait.issue (.leave k)
      returnObject obj false (.string (lit "timed-out"))) := by
  simp only [waitInSection,ne_eq,not_true_eq_false,↓reduceIte]
  rfl

theorem async_mismatch_wins (r : Realm) (k : Waiters.Key) (cap : PromiseCapability)
    (obj : ObjectId) (v w : Value) (mismatch : v ≠ w) :
    waitInSection r k (.promise cap obj) (some 0) v w =
    (do
      AtomicWait.issue (.leave k)
      returnObject obj false (.string (lit "not-equal"))) := by
  rw [waitInSection, ite_eq_left mismatch]
  rfl

theorem foreign_notify_only_queues (δ : Dispatch) (h : Heap) (k : Waiters.Key)
    (w : Waiters.Record) (cap : PromiseCapability) (rest : List Waiters.Record)
    (held : h.waiters.Held δ.host.agentSignifier k) (first : h.waiters.pending k = w :: rest)
    (async : w.capability = some cap) (other : w.agent ≠ δ.host.agentSignifier) :
    Runs δ h (notifyWaiter k w)
      {h with waiters := (h.waiters.popNotification k).enqueue w.agent cap w.result} (.ok ()) :=
  .step (.waiter (.localStep trivial) (.enqueue held first async other)) .done

theorem local_notify_calls (δ : Dispatch) (h h' : Heap) (k : Waiters.Key)
    (w : Waiters.Record) (cap : PromiseCapability) (rest : List Waiters.Record)
    (held : h.waiters.Held δ.host.agentSignifier k) (first : h.waiters.pending k = w :: rest)
    (async : w.capability = some cap) (localAgent : w.agent = δ.host.agentSignifier)
    (called : Runs δ {h with waiters := h.waiters.popNotification k}
      (AtomicWait.resolve cap w.result) h' (.ok ())) :
    Runs δ h (notifyWaiter k w) h' (.ok ()) :=
  .step (.waiter (.localStep trivial) (.resolve held first async localAgent)) called

/-- A timer racing with an earlier notification still takes and releases
the lock. It neither reads the clock nor resolves the promise again. -/
theorem timeout_after_notify (δ : Dispatch) (h h' : Heap) (k : Waiters.Key)
    (w : Waiters.Record) (enter : Executes δ h (.waiter (.enter k)) h' (.ok ()))
    (held : h'.waiters.Held δ.host.agentSignifier k) (gone : w ∉ (h'.waiters.lists k).waiters)
    (done : h'.waiters.pending k = [])
    (fresh : h'.waiters.Fresh δ.host.agentSignifier h'.memoryEvents.length) :
    Runs δ h (timeoutJob k w)
      {h' with
        waiters := h'.waiters.leaveCriticalSection δ.host.agentSignifier h'.memoryEvents.length k
        memoryEvents := h'.memoryEvents ++ [⟨.synchronize,[]⟩]}
      (.ok ()) := by
  refine .step enter (.step (.waiter (.localStep trivial) (.absent held gone)) ?_)
  exact .step (.waiter (.localStep trivial) (.leave held done fresh)) .done

theorem enqueue_uses_second_clock (δ : Dispatch) (r : Realm) (h : Heap) (k : Waiters.Key)
    (a : Nat) (cap : PromiseCapability) (t : Waiters.Time) (clock : Nat → Date.Time)
    (provided : δ.host.clock = some clock)
    (delay : Number) (computed : t.toNumber.subtract (.ofInt (clock h.timeReads).val) = delay)
    (finite : delay.isFinite = true) (valid : delay.lessThan .zero = some false) :
    let w : Waiters.Record := ⟨a,some cap,some t,.ok⟩
    Runs δ h (enqueueAtomicsWaitAsyncTimeoutJob r k w)
      {h with
        timeReads := h.timeReads + 1
        waitTimeouts := h.waitTimeouts ++ [⟨r,k,w,delay⟩]} (.ok ()) := by
  subst delay
  exact .step (.now provided) (.step (.enqueueWaitTimeout finite valid) .done)

theorem scheduled_domain {α : Type} {δ : Dispatch} {h h' : Heap} {op : Command α}
    {result : Outcome α} (step : Executes δ h op h' result) :
    match op with
    | .enqueueWaitTimeout _ _ _ n => n.isFinite = true ∧ n.lessThan .zero = some false
    | _ => True := by
  cases step <;> first | trivial | exact ⟨by assumption,by assumption⟩

theorem invalid_host_delay (δ : Dispatch) (r : Realm) (h h' : Heap) (k : Waiters.Key)
    (w : Waiters.Record) (delay : Number) (result : Outcome Unit)
    (invalid : delay.isFinite = false ∨ delay.lessThan .zero = some true) :
    ¬ Executes δ h (.enqueueWaitTimeout r k w delay) h' result := by
  intro step
  have domain : delay.isFinite = true ∧ delay.lessThan .zero = some false := scheduled_domain step
  simp [domain.1,domain.2] at invalid

end Checks.AtomicWait
