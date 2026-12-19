module

public import Ecma262.Memory
public import Ecma262.Date
public import Ecma262.Runtime.PromiseTypes

@[expose] public section

namespace Ecma262.Memory.Waiters

open Ecma262.Runtime (PromiseCapability)
set_option exponentiation.threshold 2200

/-- The fractional part of a half-tick in base 2. Use the expansion
without a tail of ones. The Boolean records whether ANY bit is set, so
a host can supply arbitrary real padding without introducing rounding. -/
structure Fraction where
  bitAt : Nat → Bool
  nonzero : Bool
  positive : nonzero = true ↔ ∃ i, bitAt i = true
  canonical : ∀ i, ∃ j, i ≤ j ∧ bitAt j = false

def Fraction.zero : Fraction :=
  ⟨fun _ => false, false, by simp, fun i => ⟨i,Nat.le_refl _,rfl⟩⟩

/-- Non-negative real milliseconds. Each half-tick is 2⁻¹⁰⁷⁵ ms, half
the least positive binary64 subnormal. -/
structure Time where
  halves : Nat
  fraction : Fraction := .zero

def Time.zero : Time := {halves := 0}
def Time.ofTicks (ticks : Nat) : Time := {halves := 2 * ticks}
def Time.ofMillis (ms : Nat) : Time := ofTicks (ms * Number.scale)

/-- Compare exact elapsed time to the binary64 delay used by the host. -/
def Time.atLeast (t : Time) : Number → Prop
  | .nan | .inf false => False
  | .inf true | .finite true _ => True
  | .finite false m => 2 * Number.ticks m ≤ t.halves

/-- 𝔽 of a non-negative real time. Every rounding boundary is an integral
number of half-ticks. At a boundary the fractional expansion distinguishes
a tie from a value strictly above the midpoint. -/
def Time.toNumber (t : Time) : Number :=
  let shift := (t.halves / 2).log2 - 52
  let unit := 2^shift
  let q := t.halves / (2*unit)
  let rem := t.halves % (2*unit)
  let extra := if rem > unit ∨ (rem = unit ∧ (t.fraction.nonzero = true ∨ q % 2 = 1)) then 1 else 0
  let rank := shift * 2^52 + (q + extra)
  if h : rank < 2047 * 2^52 then .finite false ⟨rank,h⟩ else .inf false

/-- None represents +∞. -/
abbrev Deadline := Option Time

def Deadline.due (d : Deadline) (now : Int) : Prop :=
  match d with
  | none => False
  | some t =>
    let current := 2 * now * (Number.scale : Int)
    t.halves < current ∨ ((t.halves : Int) = current ∧ t.fraction.nonzero = false)

/-- The inner option is the extended time. The outer option enforces the
non-negative domain of [[TimeoutTime]]. The real timeout supplied by DoWait
is a non-negative binary64 value in ticks, or +∞. -/
def timeoutTime (now : Int) (realTimeout : Option Nat) (padding : Time) : Option Deadline :=
  match realTimeout with
  | none => some none
  | some n =>
    let k := 2 * (now * (Number.scale : Int) + n) + padding.halves
    if k < 0 then none else some (some ⟨k.toNat,padding.fraction⟩)

abbrev Agent := Nat
structure Key where
  block : Nat
  offset : Nat
  deriving DecidableEq

def getWaiterList (block capacity offset : Nat) : Option Key :=
  if offset % 4 = 0 ∧ offset + 3 < capacity then some ⟨block,offset⟩ else none

inductive Result where
  | ok | timedOut
  deriving DecidableEq

structure Record where
  agent : Agent
  capability : Option PromiseCapability
  timeoutTime : Deadline
  result : Result := .ok

/-- The capability for waitAsync is created using %Promise% and belongs
to its creator. Distinct agents may use the same local object indices. -/
def Record.signature (r : Record) : Agent × Option (ObjectId × ObjectId × ObjectId) :=
  (r.agent,r.capability.map fun c => (c.promise,c.resolve,c.reject))

structure Sync where
  agent : Agent
  index : Nat
  deriving DecidableEq

structure WaiterList where
  waiters : List Record := []
  mostRecentLeaveEvent : Option Sync := none

inductive NotifyAction where
  | wake
  | resolve (cap : PromiseCapability) (result : Result)
  | enqueue (agent : Agent) (cap : PromiseCapability) (result : Result)

inductive Op : Type → Type where
  | enter (key : Key) : Op Unit
  | leave (key : Key) : Op Unit
  | add (key : Key) (w : Record) : Op Unit
  | remove (key : Key) (w : Record) : Op Unit
  | removeMany (key : Key) (count : Option Nat) : Op (List Record)
  | contains (key : Key) (w : Record) : Op Bool
  | expire (key : Key) (w : Record) (now : Int) : Op Record
  | notify (key : Key) (w : Record) : Op NotifyAction
  | suspend (key : Key) (w : Record) : Op Unit
  | resume (key : Key) (w : Record) (now : Option Int) : Op Result
  | dequeue : Op (PromiseCapability × Result)

structure Sleeping where
  key : Key
  record : Record
  notified : Bool := false

/-- A single cluster-wide store. The pending list holds records removed
by a notifier and awaiting NotifyWaiter within that same critical section. -/
structure State where
  lists : Key → WaiterList := fun _ => {}
  /-- Finite overrides of the everywhere-free ownership map. Every
  acquisition or release changes just the designated key. -/
  ownership : List (Key × Option Agent) := []
  pending : Key → List Record := fun _ => []
  sleeping : Agent → Option Sleeping := fun _ => none
  jobs : Agent → List (PromiseCapability × Result) := fun _ => []
  syncs : List Sync := []
  edges : List (Sync × Sync) := []


namespace State

def modify {ι α : Type} [DecidableEq ι] (f : ι → α) (i : ι) (x : α) : ι → α :=
  fun j => if j = i then x else f j

def owners : List (Key × Option Agent) → Key → Option Agent
  | [] => fun _ => none
  | (k,v) :: past => modify (owners past) k v

def owner (s : State) := owners s.ownership

theorem known (past : List (Key × Option Agent)) (k : Key) (a : Agent)
    (held : owners past k = some a) : k ∈ past.map Prod.fst := by
  induction past with
  | nil => contradiction
  | cons entry past ih =>
    rcases entry with ⟨key,v⟩
    by_cases eq : k = key
    · exact List.mem_cons.mpr (.inl eq)
    · rw [owners,modify,ite_eq_right eq] at held
      exact List.mem_cons.mpr (.inr (ih held))

def decIdle (s : State) (a : Agent) : Decidable (∀ k, s.owner k ≠ some a) :=
  decidable_of_iff (∀ k ∈ s.ownership.map Prod.fst, s.owner k ≠ some a)
    ⟨fun free k h => free k (known _ _ _ h) h, fun free k _ => free k⟩

def Fresh (s : State) (a : Agent) (i : Nat) : Prop :=
  ∀ e ∈ s.syncs, e.agent = a → e.index < i

def Free (s : State) (a : Agent) (k : Key) : Prop :=
  (∀ other, s.owner other ≠ some a) ∧ s.owner k = none

def decFree (s : State) (a : Agent) (k : Key) : Decidable (s.Free a k) := by
  letI := s.decIdle a
  unfold Free
  infer_instance

def Held (s : State) (a : Agent) (k : Key) : Prop :=
  s.owner k = some a ∧ s.sleeping a = none

/-- The initial acquisition does not emit an event. All later acquisitions
synchronize with the most recent release of this particular location. -/
def enterCriticalSection (s : State) (a : Agent) (i : Nat) (k : Key) : State :=
  let acquired := {s with ownership := (k,some a) :: s.ownership}
  match (s.lists k).mostRecentLeaveEvent with
  | none => acquired
  | some prev =>
    let event := Sync.mk a i
    {acquired with syncs := s.syncs ++ [event], edges := s.edges ++ [(prev,event)]}

def leaveCriticalSection (s : State) (a : Agent) (i : Nat) (k : Key) : State :=
  let event := Sync.mk a i
  {s with ownership := (k,none) :: s.ownership, syncs := s.syncs ++ [event],
          lists := modify s.lists k {s.lists k with mostRecentLeaveEvent := some event}}

def setWaiters (s : State) (k : Key) (ws : List Record) : State :=
  {s with lists := modify s.lists k {s.lists k with waiters := ws}}

def addWaiter (s : State) (k : Key) (w : Record) : State :=
  s.setWaiters k ((s.lists k).waiters ++ [w])

/-- The AddWaiter uniqueness assertion makes the signature identify an
occurrence in this list, independent of changes to [[Result]]. -/
def removeWaiter (s : State) (k : Key) (w : Record) : State :=
  s.setWaiters k ((s.lists k).waiters.eraseP fun x => x.signature == w.signature)

def removeWaiters (s : State) (k : Key) (count : Option Nat) : List Record × State :=
  let ws := (s.lists k).waiters
  let n := min (count.getD ws.length) ws.length
  let removed := ws.take n
  (removed, {s.setWaiters k (ws.drop n) with pending := modify s.pending k removed})

def expire (s : State) (k : Key) (w : Record) : State :=
  {s.removeWaiter k w with pending := modify s.pending k [{w with result := .timedOut}]}

def setSleep (s : State) (a : Agent) (sleep : Option Sleeping) : State :=
  {s with sleeping := modify s.sleeping a sleep}

/-- The release and publication of suspension are one transition. No other
agent can observe an unlocked location before it can wake the sleeper. -/
def suspendThisAgent (s : State) (a : Agent) (i : Nat) (k : Key) (w : Record) : State :=
  (s.leaveCriticalSection a i k).setSleep a (some {key := k, record := w})

def resume (s : State) (a : Agent) (i : Nat) (k : Key) : State :=
  (s.enterCriticalSection a i k).setSleep a none

def enqueue (s : State) (a : Agent) (cap : PromiseCapability) (result : Result) : State :=
  {s with jobs := modify s.jobs a (s.jobs a ++ [(cap,result)])}

def popNotification (s : State) (k : Key) : State :=
  {s with pending := modify s.pending k (s.pending k).tail}

end State

/-- Whether the clock must be read at wake-up. A notification does not
sample UTC. A timeout requires a finite deadline that has been reached. -/
inductive Wake : Sleeping → Option Int → Prop
  | notification (notified : sl.notified = true) : Wake sl none
  | timeout (waiting : sl.notified = false) (due : Deadline.due sl.record.timeoutTime now) :
      Wake sl (some now)

/-- A transition emits either zero or one Synchronize event. The supplied
index is the position in the surrounding agent's entire event list, which
may also contain arbitrary shared-memory or host events. -/
inductive Step (a : Agent) (i : Nat) (canBlock : Bool) (s : State) :
    {α : Type} → Op α → State → α → Bool → Prop
  | enter (ready : s.sleeping a = none) (free : s.Free a k) (fresh : s.Fresh a i) :
      Step a i canBlock s (.enter k) (s.enterCriticalSection a i k) ()
        (s.lists k).mostRecentLeaveEvent.isSome
  | leave (held : s.Held a k) (done : s.pending k = []) (fresh : s.Fresh a i) :
      Step a i canBlock s (.leave k) (s.leaveCriticalSection a i k) () true
  | add (held : s.Held a k)
      (unique : ∀ prior ∈ (s.lists k).waiters, prior.signature ≠ w.signature) :
      Step a i canBlock s (.add k w) (s.addWaiter k w) () false
  | remove (held : s.Held a k) (member : w ∈ (s.lists k).waiters) :
      Step a i canBlock s (.remove k w) (s.removeWaiter k w) () false
  | removeMany (held : s.Held a k) (clear : s.pending k = []) :
      Step a i canBlock s (.removeMany k count) (s.removeWaiters k count).2
        (s.removeWaiters k count).1 false
  | present (held : s.Held a k) (member : w ∈ (s.lists k).waiters) :
      Step a i canBlock s (.contains k w) s true false
  | absent (held : s.Held a k) (missing : w ∉ (s.lists k).waiters) :
      Step a i canBlock s (.contains k w) s false false
  | expire (held : s.Held a k) (clear : s.pending k = []) (member : w ∈ (s.lists k).waiters)
      (creator : w.agent = a) (async : w.capability = some cap)
      (due : Deadline.due w.timeoutTime now) :
      Step a i canBlock s (.expire k w now) (s.expire k w) {w with result := .timedOut} false
  | wake (held : s.Held a k) (first : s.pending k = w :: rest)
      (blocking : w.capability = none) (asleep : s.sleeping w.agent = some sl)
      (key : sl.key = k) (same : sl.record = w) (waiting : sl.notified = false) :
      Step a i canBlock s (.notify k w)
        ((s.popNotification k).setSleep w.agent (some {sl with notified := true})) .wake false
  | resolve (held : s.Held a k) (first : s.pending k = w :: rest)
      (async : w.capability = some cap) (localAgent : w.agent = a) :
      Step a i canBlock s (.notify k w) (s.popNotification k) (.resolve cap w.result) false
  | enqueue (held : s.Held a k) (first : s.pending k = w :: rest)
      (async : w.capability = some cap) (other : w.agent ≠ a) :
      Step a i canBlock s (.notify k w) ((s.popNotification k).enqueue w.agent cap w.result)
        (.enqueue w.agent cap w.result) false
  | suspend (held : s.Held a k) (done : s.pending k = []) (member : w ∈ (s.lists k).waiters)
      (creator : w.agent = a) (blocking : w.capability = none) (allowed : canBlock = true)
      (fresh : s.Fresh a i) :
      Step a i canBlock s (.suspend k w) (s.suspendThisAgent a i k w) () true
  /-- The pinned SuspendThisAgent algorithm specifies re-entry and return
  on either wake cause. It specifies no RemoveWaiter or [[Result]] update
  for a synchronous timeout, unlike the explicit waitAsync timeout job. -/
  | resume (asleep : s.sleeping a = some sl) (key : sl.key = k) (same : sl.record = w)
      (cause : Wake sl now) (free : s.Free a k) (fresh : s.Fresh a i) :
      Step a i canBlock s (.resume k w now) (s.resume a i k) w.result
        (s.lists k).mostRecentLeaveEvent.isSome
  | dequeue (ready : s.sleeping a = none) (free : ∀ k, s.owner k ≠ some a)
      (job : s.jobs a = before ++ chosen :: after) :
      Step a i canBlock s .dequeue {s with jobs := State.modify s.jobs a (before ++ after)} chosen false

def Op.protocol (a : Agent) : Op α → Prop
  | .add _ w => w.agent = a ∧ w.result = .ok
  | .remove .. => False
  | .expire _ _ t | .resume _ _ (some t) => ∃ utc : Date.Time, utc.val = t
  | _ => True

/-- Finite interference from other agents. There is no bound on the
number of steps, and an agent cannot consume the observing agent's jobs.
The raw RemoveWaiter primitive is used by the timeout job through expire. -/
inductive Interleave (self : Agent) : State → State → Prop
  | refl : Interleave self s s
  | next (other : a ≠ self) (protocol : Op.protocol a op)
      (step : Step a i canBlock s op s' out emit) (rest : Interleave self s' s'') :
      Interleave self s s''


/-- An isolated host executes the protocol without interference. The
general cluster semantics also admits any finite interleaving. -/
inductive Access (isolated : Bool) (a : Agent) (op : Op α) (s : State) : State → Prop
  | localStep (protocol : Op.protocol a op) : Access isolated a op s s
  | cluster (many : isolated = false) (others : Interleave a s before) :
      Access isolated a op s before

/-- An invocation of EnterCriticalSection, including re-entry following
SuspendThisAgent. On contention, the invocation is registered separately
from the eventually successful transition. -/
def Op.acquires : Op α → Option Key
  | .enter k | .resume k .. => some k
  | _ => none

def Op.sampled : Op α → Option Int
  | .expire _ _ t => some t
  | .resume _ _ t => t
  | _ => none

def CanRequest (s : State) (a : Agent) (k : Key) (now : Int) : Prop :=
  (∀ other, s.owner other ≠ some a) ∧
  match s.sleeping a with
  | none => True
  | some sl => sl.key = k ∧ (sl.notified = true ∨ Deadline.due sl.record.timeoutTime now)

structure Scheduled where
  cluster : State := {}
  waiting : Agent → Option Key := fun _ => none

/-- A free section is acquired in the invocation transition, enforcing
the uncontended order. Contending agents can acquire in any order. -/
inductive Tick (canBlock : Agent → Bool) (clock : Agent → Int) (s : Scheduled) : Scheduled → Prop
  | idle : Tick canBlock clock s s
  | contention (available : s.waiting a = none) (request : CanRequest s.cluster a k (clock a))
      (busy : (s.cluster.owner k).isSome = true) :
      Tick canBlock clock s {s with waiting := State.modify s.waiting a (some k)}
  | run (allowed : s.waiting a = none ∨ ∃ k, s.waiting a = some k ∧ Op.acquires op = some k)
      (protocol : Op.protocol a op) (time : ∀ t, Op.sampled op = some t → t = clock a)
      (advance : Step a i (canBlock a) s.cluster op next out emit) :
      Tick canBlock clock s ⟨next,State.modify s.waiting a none⟩

/-- The no-starvation requirement is a constraint on complete schedules,
not a finite upper bound on contention. A completed finite schedule can
stutter thereafter, provided it has no pending lock invocations. -/
structure Schedule where
  canBlock : Agent → Bool
  clock : Nat → Agent → Date.Time
  state : Nat → Scheduled
  start : state 0 = {}
  tick : ∀ n, Tick canBlock (fun a => (clock n a).val) (state n) (state (n+1))
  fair : ∀ n a k, (state n).waiting a = some k →
    ∃ m, n < m ∧ (state m).waiting a = none

def eventRef (x : Execution E) (e : E) : Sync := ⟨x.agent e,x.index e⟩

/-- Account for Synchronize events in the full candidate execution, where
their positions interleave with the other kinds of events. -/
structure SyncTrace (x : Execution E) (states : Nat → State) : Prop where
  emitted : ∀ n ref, ref ∈ (states n).syncs →
    ∃ e, eventRef x e = ref ∧ x.event e = .synchronize
  covered : ∀ e, x.event e = .synchronize → ∃ n, eventRef x e ∈ (states n).syncs
  agentEdges : ∀ e f, x.agentSync e f ↔
    ∃ n, (eventRef x e,eventRef x f) ∈ (states n).edges

def Schedule.matchesExecution (schedule : Schedule) (x : Execution E) : Prop :=
  SyncTrace x (fun n => (schedule.state n).cluster)

theorem SyncTrace.happensBefore {x : Execution E} {states} (trace : SyncTrace x states)
    (recorded : (eventRef x e,eventRef x f) ∈ (states n).edges) : x.hb e f :=
  .edge (.inr (.inl (.inr (.inl ((trace.agentEdges e f).mpr ⟨n,recorded⟩)))))

theorem State.jobs_enter (s : State) (a i k target) :
    (s.enterCriticalSection a i k).jobs target = s.jobs target := by
  unfold enterCriticalSection
  split <;> rfl

theorem Step.otherJobs {α} {op : Op α} {out : α} (step : Step a i canBlock s op s' out emit)
    (other : a ≠ target) : ∃ extra, s'.jobs target = s.jobs target ++ extra := by
  cases step <;> try exact ⟨[], (List.append_nil _).symm⟩
  case enter => exact ⟨[], by simp [State.jobs_enter]⟩
  case resume => exact ⟨[], by simp [State.resume,State.setSleep,State.jobs_enter]⟩
  case enqueue =>
    simp only [State.enqueue,State.modify,State.popNotification]
    split
    · subst target; exact ⟨_,rfl⟩
    · exact ⟨[], (List.append_nil _).symm⟩
  case dequeue => exact ⟨[], by simp [State.modify,Ne.symm other]⟩

theorem Interleave.preservesJobs (steps : Interleave self s s') :
    ∃ extra, s'.jobs self = s.jobs self ++ extra := by
  induction steps with
  | refl => exact ⟨[], (List.append_nil _).symm⟩
  | next other _ step _ ih =>
    obtain ⟨first,append⟩ := step.otherJobs other
    obtain ⟨last,tail⟩ := ih
    exact ⟨first ++ last, by rw [tail,append,List.append_assoc]⟩

end Ecma262.Memory.Waiters
