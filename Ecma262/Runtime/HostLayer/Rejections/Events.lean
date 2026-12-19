module

public import Ecma262.Runtime.HostLayer.Boundary
public import Ecma262.Runtime.JobCallback.Laws
public import Ecma262.Runtime.EnvironmentRecords.Effects
public import Ecma262.Runtime.PromiseCore

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.HostLayer.Rejections

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

inductive Operation where
  | reject | handle
  deriving DecidableEq

def Operation.text : Operation → JSString
  | .reject => lit "reject"
  | .handle => lit "handle"

def Operation.flag : Operation → Bool
  | .reject => false
  | .handle => true

def event (h : Heap) (obj : ObjectId) (op : Operation) : Heap :=
  {h with rejectionEvents := h.rejectionEvents ++ [(obj,op.flag)]}

def notify (h : Heap) (obj : ObjectId) (handled : Bool) (op : Operation) : Heap :=
  if handled then h else event h obj op

def emitted (obj : ObjectId) (handled : Bool) (op : Operation) :=
  if handled then [] else [(obj,op.flag)]

theorem notify_events (h : Heap) (obj : ObjectId) (handled : Bool) (op : Operation) :
    (notify h obj handled op).rejectionEvents = h.rejectionEvents ++ emitted obj handled op := by
  cases handled <;> simp [notify,event,emitted]

variable {δ : Dispatch} {h f : Heap} {obj : ObjectId} {op : Operation} {handled : Bool}
    {out : Outcome Unit} {r : Realm} {arg : Value} {react : PromiseReaction}

def CommandEffect (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .trackRejection o flag, answer =>
    f = {h with rejectionEvents := h.rejectionEvents ++ [(o,flag)]} ∧ answer = .ok ()
  | _, .enqueuePromise job owner, answer =>
    f = {h with promiseJobs := h.promiseJobs ++
      [ScheduledPromiseJob.mk job owner (getActiveScriptOrModule h.contexts)]} ∧ answer = .ok ()
  | _, .write o c, answer => (∃ old, h.objects o = some old) ∧ f = h.set o c ∧ answer = .ok ()
  | _, .reserveSuspension, answer =>
    f = {h with nextSuspension := h.nextSuspension+1} ∧ answer = .ok h.nextSuspension
  | _, _, _ => True

theorem witnessed {cmd : Command α} {answer : Outcome α} (step : Executes δ h cmd f answer) :
    CommandEffect h f cmd answer := by
  cases step <;> try exact True.intro
  case trackRejection => exact ⟨rfl,rfl⟩
  case enqueuePromise => exact ⟨rfl,rfl⟩
  case write old => exact ⟨⟨_,old⟩,rfl,rfl⟩
  case reserveSuspension => exact ⟨rfl,rfl⟩

theorem tracker_iff :
    Runs δ h (rejectionTracker obj op.flag) f out ↔ f = event h obj op ∧ out = .ok () := by
  rw [rejectionTracker,issue_iff]
  exact ⟨witnessed,fun ⟨eq,result⟩ => by subst f out; exact .trackRejection⟩

/-- The default observer returns unused. Erasing the instrumented event
restores the entire input heap, including the promise job queue. -/
theorem unused (done : Runs δ h (rejectionTracker obj op.flag) f out) :
    {f with rejectionEvents := h.rejectionEvents} = h ∧ out = .ok () := by
  obtain ⟨rfl,rfl⟩ := tracker_iff.mp done
  exact ⟨rfl,rfl⟩

/-- Nested operations may call the tracker during handler registration.
Even abrupt, asynchronous or re-entrant executions cannot retract or
reorder earlier events. -/
theorem history {p : Program α} {answer : Outcome α} (work : Runs δ h p f answer) :
    h.rejectionEvents <+: f.rejectionEvents := by
  induction work using Runs.rec
    (motive_2 := fun {_ _} a _ _ b _ _ => a.rejectionEvents <+: b.rejectionEvents)
    (motive_3 := fun {_} a _ b _ _ _ => a.rejectionEvents <+: b.rejectionEvents)
    (motive_4 := fun a _ _ _ b _ => a.rejectionEvents <+: b.rejectionEvents)
    (motive_5 := fun {_} a _ b _ _ => a.rejectionEvents <+: b.rejectionEvents)
  all_goals try first
    | exact List.prefix_refl _
    | assumption
    | apply List.IsPrefix.trans <;> assumption
  case saveGenerator => exact id
  case generatorPause point _ _ _ _ _ _ _ _ ih => cases point <;> exact ih
  case trackRejection => exact List.prefix_append _ _
  case growBuffer allowed ih => cases allowed <;> exact ih

private theorem readonly_loop {body : σ → Program (σ ⊕ α)} {answer : Outcome α}
    (steps : Repeats δ h state body f answer)
    (ro : ∀ start finish x y, Runs δ start (body x) finish y → finish = start) : f = h := by
  induction steps using Repeats.rec
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ => True) with
  | stop run _ | abrupt run _ => exact ro _ _ _ _ run
  | more first _ _ ih => exact (ih ro).trans (ro _ _ _ _ first)
  | _ => trivial

theorem lookup_preserved {answer : Outcome Realm}
    (work : Runs δ h (getFunctionRealm r obj) f answer) : f = h := by
  unfold getFunctionRealm at work
  apply readonly_loop (Conventions.repeat_iff.mp work)
  intro start finish fn result run
  cases run with
  | step cmd tail =>
    obtain ⟨c,found,rfl,eq⟩ := EnvironmentRecords.evidence cmd
    cases eq
    cases realm : c.realm <;> simp only [Program.bind,realm] at tail
    · cases code : c.flavor <;> simp only [code] at tail <;> first | cases tail; rfl | skip
      case proxy slots => cases slots <;> cases tail <;> rfl
    · cases tail; rfl

theorem job_realm {answer : Outcome Realm} {cb : JobCallback}
    (work : Runs δ h (jobRealm r cb) f answer) : f = h ∧ ∃ owner, answer = .ok owner := by
  unfold jobRealm at work
  obtain ⟨_,_,read,rest⟩ := Conventions.steps_iff.mp work
  obtain ⟨res,rfl,looked⟩ := JobCallback.uncapture read
  have same := lookup_preserved looked
  cases res <;> cases rest <;> exact ⟨same,_,rfl⟩

end Ecma262.Runtime.HostLayer.Rejections
