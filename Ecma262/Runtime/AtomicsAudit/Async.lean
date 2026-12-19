module

public import Ecma262.Runtime.AtomicsAudit.Read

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

open Memory
open TemplateAudit (Exact)
variable {dur : Option Nat} {e seen : Value} {w : Waiters.Record} {dest : Destination}
  {cap : PromiseCapability} {obj : ObjectId} {d : Deadline} {time : Waiters.Time} {isAsync : Bool}

def first (r : Realm) (asyncFlag : Bool) : Cell :=
  {base := (ProxyAudit.empty r).base.put (key "async") ⟨.data (.boolean asyncFlag) true,true,true⟩}

def pair (r : Realm) (asyncFlag : Bool) (value : Value) : Cell :=
  {base := (first r asyncFlag).base.put (key "value") ⟨.data value true,true,true⟩}

def publish (h : Heap) (r : Realm) (o : ObjectId) (asyncFlag : Bool) (value : Value) :=
  (h.set o (first r asyncFlag)).set o (pair r asyncFlag value)

theorem fields (r : Realm) (asyncFlag : Bool) (value : Value) :
    (pair r asyncFlag value).base.own (key "async") =
      some ⟨.data (.boolean asyncFlag) true,true,true⟩ ∧
    (pair r asyncFlag value).base.own (key "value") =
      some ⟨.data value true,true,true⟩ := ⟨rfl,rfl⟩

theorem returned (blank : h.objects obj = some (ProxyAudit.empty r))
    (flag : Bool) (value : Value) :
    Exact dispatch h (AtomicWait.returnObject obj flag value)
      (publish h r obj flag value) (.object obj) := by
  have a : Exact dispatch h (createDataPropertyOrThrow obj (key "async") (.boolean flag))
      (h.set obj (first r flag)) () :=
    ProxyAudit.field (b := (ProxyAudit.empty r).base) blank rfl
  have b : Exact dispatch (h.set obj (first r flag))
      (createDataPropertyOrThrow obj (key "value") value) (publish h r obj flag value) () :=
    ProxyAudit.field (b := (first r flag).base) (Heap.get_set ..) rfl
  intro last out
  simp only [AtomicWait.returnObject,Bind.bind,ProxyAudit.exact_bind a,ProxyAudit.exact_bind b]
  exact ArrayInstances.done_iff

def sample (δ : Dispatch) (h final : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .now, out => out.isOk = true ∧ final.objects = h.objects ∧ final.waitCount = h.waitCount ∧
      final.timeReads = h.timeReads + 1 ∧
      ∀ clock, δ.host.clock = some clock →
        out = .ok (clock h.timeReads) ∧ final = {h with timeReads := h.timeReads + 1}
  | _, _, _ => True

theorem sampled {α} {cmd : Command α} {out : Outcome α} (step : Executes δ h cmd final out) :
    sample δ h final cmd out := by
  cases step <;> try exact True.intro
  case virtualNow _ none _ => exact ⟨rfl,rfl,rfl,rfl,by simp [none]⟩
  case now provided => exact ⟨rfl,rfl,rfl,rfl,by simp [provided]⟩

def Scheduled (δ : Dispatch) (r : Realm) (h final : Heap) (k : Waiters.Key)
    (w : Waiters.Record) :=
  match w.timeoutTime with
  | none => final = h
  | some deadline =>
    ∃ mid now, Executes δ h .now mid (.ok now) ∧
      let delay := deadline.toNumber.subtract (.ofInt now.val)
      delay.isFinite = true ∧ delay.lessThan .zero = some false ∧
      final = {mid with waitTimeouts := mid.waitTimeouts ++ [ScheduledWaitTimeout.mk r k w delay]}

theorem fin_iff (finite : w.timeoutTime = some time) :
    Runs δ h (AtomicWait.enqueueAtomicsWaitAsyncTimeoutJob r k w) final out ↔
      Scheduled δ r h final k w ∧ out = .ok () := by
  simp only [Scheduled,AtomicWait.enqueueAtomicsWaitAsyncTimeoutJob,finite]
  constructor
  · intro run
    rcases Conventions.question_iff.mp run with ⟨_,_,now,enqueue⟩|⟨_,err,_⟩
    · obtain ⟨a,b,eq,rfl⟩ := effect (HostLayer.issue_iff.mp enqueue)
      exact ⟨⟨_,_,HostLayer.issue_iff.mp now,a,b,eq⟩,rfl⟩
    · have step := HostLayer.issue_iff.mp err
      have bad := (sampled step).1
      contradiction
  · rintro ⟨⟨_,_,now,finite,valid,rfl⟩,rfl⟩
    exact .step now (.step (.enqueueWaitTimeout finite valid) .done)

theorem Scheduled.same (scheduled : Scheduled δ r h final k w) : final.objects = h.objects := by
  unfold Scheduled at scheduled
  split at scheduled
  · rw [scheduled]
  · obtain ⟨_,_,step,_,_,rfl⟩ := scheduled
    exact (sampled step).2.1

theorem Added.same (added : Added δ h final k dest dur d) : final.objects = h.objects := by
  obtain ⟨_,_,now,_,add⟩ := added
  exact (stable add).trans (sampled now).2.1

def deferred (r : Realm) (k : Waiters.Key) (cap : PromiseCapability) (o : ObjectId)
    (w : Waiters.Record) : Program Value := do
  if w.timeoutTime.isSome then AtomicWait.enqueueAtomicsWaitAsyncTimeoutJob r k w
  AtomicWait.issue (.leave k)
  AtomicWait.returnObject o true (.object cap.promise)

theorem deferred_iff :
    Runs δ h (deferred r k cap obj w) final (.ok v) ↔
      ∃ mid stop, Scheduled δ r h mid k w ∧ Executes δ mid (.waiter (.leave k)) stop (.ok ()) ∧
        Runs δ stop (AtomicWait.returnObject obj true (.object cap.promise)) final (.ok v) := by
  unfold deferred
  cases due : w.timeoutTime with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,ite_false,Scheduled,due]
    constructor
    · intro run
      obtain ⟨_,_,leave,done⟩ := normal run
      exact ⟨_,_,rfl,HostLayer.issue_iff.mp leave,done⟩
    · rintro ⟨_,_,rfl,leave,done⟩
      exact .step leave done
  | some t =>
    simp only [Option.isSome_some,ite_true]
    constructor
    · intro run
      obtain ⟨_,_,enqueue,more⟩ := normal run
      obtain ⟨_,_,leave,done⟩ := normal more
      exact ⟨_,_,((fin_iff due).mp enqueue).1,HostLayer.issue_iff.mp leave,done⟩
    · rintro ⟨_,_,scheduled,leave,done⟩
      exact Runs.bind_normal ((fin_iff due).mpr ⟨scheduled,rfl⟩) (.step leave done)

def fast (dur : Option Nat) (expected seen : Value) : Option Value :=
  if expected ≠ seen then some (.string (lit "not-equal"))
  else if dur = some 0 then some (.string (lit "timed-out")) else none

theorem async_plan :
    AtomicWait.waitInSection r k (.promise cap obj) dur e seen =
    match fast dur e seen with
    | some result => AtomicWait.immediate k (.promise cap obj) result
    | none => beginWait k (.promise cap obj) dur (deferred r k cap obj) := by
  by_cases same : e = seen
  · subst seen
    by_cases zero : dur = some 0 <;>
      simp only [AtomicWait.waitInSection,fast,ne_eq,not_true_eq_false,zero,↓reduceIte] <;> rfl
  · simp only [AtomicWait.waitInSection,fast,ite_eq_left same]

def AsyncResult (δ : Dispatch) (r : Realm) (h final : Heap) (k : Waiters.Key)
    (cap : PromiseCapability) (obj : ObjectId) (dur : Option Nat) (e seen : Value) :=
  match fast dur e seen with
  | some result => ∃ stop, Executes δ h (.waiter (.leave k)) stop (.ok ()) ∧
      final = publish stop r obj false result
  | none => ∃ mid d after stop, Added δ h mid k (.promise cap obj) dur d ∧
      Scheduled δ r mid after k (record δ (.promise cap obj) d) ∧
      Executes δ after (.waiter (.leave k)) stop (.ok ()) ∧
      final = publish stop r obj true (.object cap.promise)

theorem async_iff (blank : h.objects obj = some (ProxyAudit.empty r)) :
    Runs dispatch h (AtomicWait.waitInSection r k (.promise cap obj) dur e seen) final (.ok v) ↔
      AsyncResult dispatch r h final k cap obj dur e seen ∧ v = .object obj := by
  rw [async_plan,AsyncResult]
  split
  · constructor
    · intro run
      obtain ⟨_,_,leave,done⟩ := normal run
      have left := HostLayer.issue_iff.mp leave
      obtain ⟨rfl,eq⟩ := (returned (by rw [stable left,blank]) _ _ _ _).mp done
      exact ⟨⟨_,left,rfl⟩,Except.ok.inj eq⟩
    · rintro ⟨⟨_,left,rfl⟩,rfl⟩
      exact .step left (returned (by rw [stable left,blank]) _ _).run
  · rw [added_iff]
    constructor
    · rintro ⟨_,_,added,tail⟩
      obtain ⟨_,_,scheduled,leave,done⟩ := deferred_iff.mp tail
      obtain ⟨rfl,eq⟩ := (returned (by rw [stable leave,scheduled.same,added.same,blank])
        _ _ _ _).mp done
      exact ⟨⟨_,_,_,_,added,scheduled,leave,rfl⟩,Except.ok.inj eq⟩
    · rintro ⟨⟨_,_,_,_,added,scheduled,leave,rfl⟩,rfl⟩
      exact ⟨_,_,added,deferred_iff.mpr ⟨_,_,scheduled,leave,
        (returned (by rw [stable leave,scheduled.same,added.same,blank]) _ _).run⟩⟩

/-- Exact public waitAsync normal outcomes. No AgentCanSuspend guard
occurs. Both fast paths still require actual prior promise creation. -/
theorem Installed.waitAsync_iff (installed : Installed r h) (link : Link r h .waitAsync fn) :
    Runs dispatch h (publicCall r .waitAsync args) final (.ok v) ↔
    ∃ stop mid k cap obj t e seen,
      Witness dispatch r args .«async» (enter h r fn) mid k (.promise cap obj) t e seen ∧
      AsyncResult dispatch r mid stop k cap obj (AtomicWait.realTimeout t) e seen ∧
      v = .object obj ∧ final = {stop with contexts := h.contexts} := by
  rw [installed.success link]
  constructor
  · rintro ⟨stop,raw,restored⟩
    obtain ⟨_,_,_,_,_,_,wtn,sec⟩ := (witness_iff (mode := .«async»)).mp raw
    obtain ⟨_,_,rfl,blank⟩ := wtn.promise
    obtain ⟨res,obj⟩ := (async_iff blank).mp sec
    exact ⟨stop,_,_,_,_,_,_,_,wtn,res,obj,restored⟩
  · rintro ⟨_,_,_,_,_,_,_,_,wtn,answer,obj,back⟩
    obtain ⟨_,_,eq,blank⟩ := wtn.promise
    cases eq
    exact ⟨_,witness_iff.mpr ⟨_,_,_,_,_,_,wtn,(async_iff blank).mpr ⟨answer,obj⟩⟩,back⟩

end Ecma262.Runtime.AtomicsAudit
