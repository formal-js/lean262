module

public import Ecma262.Runtime.AtomicsAudit.Prelude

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
variable {dur : Option Nat} {e seen : Value} {w : Waiters.Record} {dest : Destination}
  {cap : PromiseCapability} {obj : ObjectId} {due : Deadline} {time : Waiters.Time}

open Memory.Waiters in
def action (a : Agent) (s state : State) : {α : Type} → Op α → α → Prop
  | _, .resume _ w now, result =>
    result = w.result ∧ (∀ n, now = some n → Deadline.due w.timeoutTime n)
  | _, .removeMany k count, ws =>
    state = (s.removeWaiters k count).2 ∧ ws = (s.removeWaiters k count).1
  | _, .add k w, _ => state = s.addWaiter k w ∧
      ∀ prior ∈ (s.lists k).waiters, prior.signature ≠ w.signature
  | _, .notify k w, result =>
    (∃ rest, s.pending k = w :: rest) ∧
      match result with
      | .wake => w.capability = none ∧ ∃ sl, s.sleeping w.agent = some sl ∧
          sl.key = k ∧ sl.record = w ∧ sl.notified = false ∧
          state = (s.popNotification k).setSleep w.agent (some {sl with notified := true})
      | .resolve c value => w.capability = some c ∧ w.agent = a ∧ value = w.result ∧
          state = s.popNotification k
      | .enqueue target c value => w.capability = some c ∧ w.agent ≠ a ∧
          target = w.agent ∧ value = w.result ∧ state = (s.popNotification k).enqueue target c value
  | _, .contains k w, found => (found = true ↔ w ∈ (s.lists k).waiters) ∧ state = s
  | _, .expire k w now, result => Deadline.due w.timeoutTime now ∧ w.agent = a ∧
      w.capability.isSome = true ∧ state = s.expire k w ∧ result = {w with result := .timedOut}
  | _, _, _ => True

open Memory.Waiters in
theorem action_of_step {a i can s state α} {op : Op α} {x emit}
    (step : Step a i can s op state x emit) : action a s state op x := by
  cases step <;> first | exact True.intro | exact ⟨rfl,rfl⟩ | skip
  case resume _ _ same cause _ _ =>
    refine ⟨rfl,?_⟩
    cases cause with
    | notification => simp
    | timeout _ reached =>
      rintro _ eq
      cases eq
      rw [← same]
      exact reached
  case add _ unique => exact ⟨rfl,unique⟩
  case wake _ first blocking asleep key same waiting =>
    exact ⟨⟨_,first⟩,blocking,_,asleep,key,same,waiting,rfl⟩
  case resolve _ first promise owner => exact ⟨⟨_,first⟩,promise,owner,rfl,rfl⟩
  case enqueue _ first promise other => exact ⟨⟨_,first⟩,promise,other,rfl,rfl,rfl⟩
  case present _ mem => exact ⟨by simp [mem],rfl⟩
  case absent _ missing => exact ⟨by simp [missing],rfl⟩
  case expire _ _ _ owner promise due => exact ⟨due,owner,by simp [promise],rfl,rfl⟩

theorem resume_op {now : Option Int} {out : Outcome Waiters.Result}
    (run : Executes δ h (.waiter (.resume k w now)) final out) :
    out = .ok w.result ∧ (∀ n, now = some n → Waiters.Deadline.due w.timeoutTime n) := by
  obtain ⟨_,_,_,_,_,step,_,rfl⟩ := effect run
  obtain ⟨result,reached⟩ := action_of_step step
  exact ⟨by rw [result],reached⟩

/-- Neither wake cause changes [[Result]] in SuspendThisAgent in this draft.
For a clock wake, the deadline really must be finite and due. -/
theorem wake {out : Outcome Waiters.Result} (step : Executes δ h (.resumeWait k w) final out) :
    out = .ok w.result ∧
      (Executes δ h (.waiter (.resume k w none)) final out ∨
        ∃ mid now, Executes δ h .now mid (.ok now) ∧ Waiters.Deadline.due w.timeoutTime now.val ∧
        Executes δ mid (.waiter (.resume k w (some now.val))) final out) := by
  rcases effect step with notify|⟨_,_,clock,timeout⟩
  · exact ⟨(resume_op notify).1,.inl notify⟩
  · exact ⟨(resume_op timeout).1,.inr ⟨_,_,clock,(resume_op timeout).2 _ rfl,timeout⟩⟩

def record (δ : Dispatch) (dest : Destination) (d : Deadline) : Waiters.Record :=
  ⟨δ.host.agentSignifier,dest.capability,d,.ok⟩

/-- Common part of both non-immediate branches. The padding stream is
indexed by wait attempts after the equality and async fast-path tests. -/
def Added (δ : Dispatch) (h final : Heap) (k : Waiters.Key) (dest : Destination)
    (dur : Option Nat) (d : Deadline) :=
  ∃ mid now, Executes δ h .now mid (.ok now) ∧
    Waiters.timeoutTime now.val dur (δ.host.waitPadding mid.waitCount) = some d ∧
    Executes δ {mid with waitCount := mid.waitCount + 1}
      (.waiter (.add k (record δ dest d))) final (.ok ())

def beginWait (k : Waiters.Key) (dest : Destination) (dur : Option Nat)
    (cont : Waiters.Record → Program Value) : Program Value := do
  let me ← agentSignifier
  let now ← Program.issue .now
  let padding ← Program.issue .waitPadding
  let deadline ← required (Waiters.timeoutTime now.val dur padding)
  let w : Waiters.Record := ⟨me,dest.capability,deadline,.ok⟩
  AtomicWait.issue (.add k w)
  cont w

theorem added_iff {cont : Waiters.Record → Program Value} :
    Runs δ h (beginWait k dest dur cont) final (.ok v) ↔
    ∃ mid d, Added δ h mid k dest dur d ∧ Runs δ mid (cont (record δ dest d)) final (.ok v) := by
  unfold beginWait
  constructor
  · intro run
    obtain ⟨_,_,sign,a⟩ := normal run
    obtain ⟨rfl,id⟩ := effect (HostLayer.issue_iff.mp sign)
    cases id
    obtain ⟨_,_,time,b⟩ := normal a
    obtain ⟨_,_,padding,c⟩ := normal b
    obtain ⟨rfl,pad⟩ := effect (HostLayer.issue_iff.mp padding)
    cases pad
    obtain ⟨_,_,deadline,d⟩ := normal c
    obtain ⟨rfl,due⟩ := needed deadline
    obtain ⟨_,_,add,tail⟩ := normal d
    exact ⟨_,_,⟨_,_,HostLayer.issue_iff.mp time,due,HostLayer.issue_iff.mp add⟩,tail⟩
  · rintro ⟨_,_,⟨_,_,time,due,add⟩,tail⟩
    refine .step .agentSignifier (.step time (.step .waitPadding ?_))
    simp only [Program.bind,due]
    exact .step .resolve (.step add tail)

def blocked (k : Waiters.Key) (w : Waiters.Record) : Program Value := do
  AtomicWait.issue (.suspend k w)
  let result ← Program.issue (.resumeWait k w)
  AtomicWait.issue (.leave k)
  return AtomicWait.resultValue result

def Blocking (δ : Dispatch) (h final : Heap) (k : Waiters.Key) (dur : Option Nat) :=
  ∃ mid d sleeping resumed,
    Added δ h mid k .blocking dur d ∧
    Executes δ mid (.waiter (.suspend k (record δ .blocking d))) sleeping (.ok ()) ∧
    Executes δ sleeping (.resumeWait k (record δ .blocking d)) resumed (.ok .ok) ∧
    Executes δ resumed (.waiter (.leave k)) final (.ok ())

theorem sync_iff :
    Runs δ h (AtomicWait.waitInSection r k .blocking dur e seen) final (.ok v) ↔
    (e ≠ seen ∧ Executes δ h (.waiter (.leave k)) final (.ok ()) ∧
      v = .string (lit "not-equal")) ∨
    (e = seen ∧ Blocking δ h final k dur ∧ v = .string (lit "ok")) := by
  rw [AtomicWait.waitInSection]
  split
  · rename_i ne
    simp only [ne_eq,ne,not_false_eq_true,true_and,false_and,or_false]
    constructor
    · intro run
      obtain ⟨_,_,leave,tail⟩ := normal run
      cases tail
      exact ⟨HostLayer.issue_iff.mp leave,rfl⟩
    · rintro ⟨leave,rfl⟩
      exact .step leave .done
  · rename_i eq
    have same := Classical.not_not.mp eq
    subst seen
    simp only [ne_eq,not_true_eq_false,false_and,false_or,true_and]
    change Runs _ _ (beginWait k .blocking dur (blocked k)) _ _ ↔ _
    rw [added_iff]
    constructor
    · rintro ⟨_,_,added,last⟩
      obtain ⟨_,_,suspend,a⟩ := normal last
      obtain ⟨_,_,resume,b⟩ := normal a
      have awake := HostLayer.issue_iff.mp resume
      have result := (wake awake).1
      cases result
      obtain ⟨_,_,leave,tail⟩ := normal b
      cases tail
      exact ⟨⟨_,_,_,_,added,HostLayer.issue_iff.mp suspend,awake,
        HostLayer.issue_iff.mp leave⟩,rfl⟩
    · rintro ⟨⟨_,_,_,_,added,suspend,resume,leave⟩,rfl⟩
      exact ⟨_,_,added,.step suspend (.step resume (.step leave .done))⟩
  all_goals simp

theorem Witness.sync {t : Number} (wtn : Witness δ r args .sync h final k dest t e seen) :
    dest = .blocking ∧ δ.host.agentCanSuspend = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,guard,_,_,_,destination,_⟩ := wtn
  cases destination
  exact ⟨rfl,guard rfl⟩

/-- Public synchronous behaviour including the two literal return strings.
In particular a zero timeout on equal input follows the suspension algorithm. -/
theorem Installed.wait_iff (installed : Installed r h) (link : Link r h .wait fn) :
    Runs dispatch h (publicCall r .wait args) final (.ok v) ↔
    ∃ stop mid k t e seen, Witness dispatch r args .sync (enter h r fn) mid k .blocking t e seen ∧
      ((e ≠ seen ∧ Executes dispatch mid (.waiter (.leave k)) stop (.ok ()) ∧
        v = .string (lit "not-equal")) ∨
      (e = seen ∧ Blocking dispatch mid stop k (AtomicWait.realTimeout t) ∧
        v = .string (lit "ok"))) ∧ final = {stop with contexts := h.contexts} := by
  rw [installed.success link]
  constructor
  · rintro ⟨stop,raw,restored⟩
    obtain ⟨_,_,_,_,_,_,wtn,sectionRun⟩ := (witness_iff (mode := .sync)).mp raw
    cases wtn.sync.1
    exact ⟨stop,_,_,_,_,_,wtn,sync_iff.mp sectionRun,restored⟩
  · rintro ⟨_,_,_,_,_,_,wtn,answer,back⟩
    exact ⟨_,witness_iff.mpr ⟨_,_,_,_,_,_,wtn,sync_iff.mpr answer⟩,back⟩

theorem Installed.wait_normal (installed : Installed r h)
    (run : Runs dispatch h (publicCall r .wait args) final (.ok v)) :
    host.agentCanSuspend = true ∧ (v = .string (lit "not-equal") ∨ v = .string (lit "ok")) := by
  obtain ⟨_,link⟩ := installed.methods .wait
  obtain ⟨_,_,_,_,_,_,wtn,answer,_⟩ := (installed.wait_iff link).mp run
  exact ⟨wtn.sync.2,answer.imp (fun m => m.2.2) (fun s => s.2.2)⟩

end Ecma262.Runtime.AtomicsAudit
