module

public import Ecma262.Runtime.ScheduleAudit.Delivery
public import Ecma262.Runtime.ReferenceRecords.Calls

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ScheduleAudit
open JobSchedule

/-- A fulfilled promise, no user handler, and a derived capability.
NewPromiseReactionJob sets the realm to null. The capability can come
from a species constructor, whose two functions need only be callable. -/
def forwarding (cap : PromiseCapability) (arg : Value) (origin : Option ScriptOrModule) :
    ScheduledPromiseJob := ⟨.reaction ⟨some cap,false,none⟩ arg,none,origin⟩

variable {δ : Dispatch} {r : Realm} {cap : PromiseCapability} {h final : Heap}
    {obj : ObjectId} {c : Cell} {arg : Value} {origin : Option ScriptOrModule}

theorem forwarding_allowed (a : Agent) : Allowed a (forwarding cap arg origin) :=
  ⟨rfl,rfl⟩

theorem forwarding_enqueued (present : h.objects obj = some c)
    (fulfilled : c.promise = some ⟨.fulfilled arg,handled⟩) :
    Runs δ h (performPromiseThen r obj .undefined .undefined (some cap))
      ({h with promiseJobs := h.promiseJobs ++
        [forwarding cap arg (getActiveScriptOrModule h.contexts)]}.set obj
        {c with promise := some ⟨.fulfilled arg,true⟩}) (.ok (.object cap.promise)) := by
  refine .step (.read present) ?_
  simp only [Program.bind,fulfilled]
  exact .step .resolve (.step .enqueuePromise (.step (.write present) .done))

theorem forwarding_program (r : Realm) :
    runPromiseJob r (forwarding cap arg origin).job =
      Program.bind (call (.object cap.resolve) .undefined [arg]) (fun v => .done (some v)) := rfl

theorem forwarding_throws
    (throws : Runs δ h (call (.object cap.resolve) .undefined [arg]) final (.error err)) :
    Runs δ h (runPromiseJob r (forwarding cap arg origin).job) final (.error err) := by
  rw [forwarding_program]
  exact throws.bind_abrupt

theorem forwarding_normal :
    Runs δ h (runPromiseJob r (forwarding cap arg origin).job) final (.ok answer) ↔
      ∃ value, Runs δ h (call (.object cap.resolve) .undefined [arg]) final (.ok value) ∧
        answer = some value := by
  rw [forwarding_program,Conventions.question_iff]
  constructor
  · rintro (⟨_,v,res,ret⟩|⟨_,_,bad⟩)
    · cases ret; exact ⟨v,res,rfl⟩
    · cases bad
  · rintro ⟨v,res,rfl⟩
    exact .inl ⟨_,v,res,.done⟩

/-- A precise conflict between the no-code rule of sec-jobs and the
ordinary Call in sec-newpromisereactionjob. Even a non-throwing user
resolver cannot be invoked in this particular null-realm delivery.
This conclusion is local to the actual heap selected for invocation. -/
theorem user_resolver (found : h.objects cap.resolve = some c)
    (ordinary : c.flavor = .function slots) :
    ¬ Invoke δ r h (.promise (forwarding cap arg origin)) final := by
  intro invoke
  cases invoke with
  | promise normal restricted =>
    obtain ⟨v,called,_⟩ := forwarding_normal.mp (restricted rfl)
    change ReferenceRecords.run _ _ _ _ _ at called
    rw [ReferenceRecords.run_call,ReferenceRecords.dispatchCall,ReferenceRecords.followed_ok] at called
    obtain ⟨_,cell,⟨_,stored,rfl,eq⟩,body⟩ := called
    cases eq
    cases Option.some.inj (stored.symm.trans found)
    split at body
    · obtain ⟨fn,program,read,chosen,_⟩ := body
      cases Option.some.inj (read.symm.trans found)
      simp [withoutFunctionCode,entersFunction,ordinary] at chosen
    · cases body.2

/-- If the resolving call has no normal run, neither can this job.
In particular the scheduler cannot silently replace a throw with success. -/
theorem abrupt_only
    (noReturn : ∀ v, ¬Runs δ h (call (.object cap.resolve) .undefined [arg]) final (.ok v)) :
    ¬ Invoke δ r h (.promise (forwarding cap arg origin)) final := by
  intro invoke
  cases invoke with
  | promise normal _ =>
    obtain ⟨v,run,_⟩ := forwarding_normal.mp normal
    exact noReturn v run

/-- An admissible job with no permitted invocation heap cannot be
included in a complete schedule. This is stronger than showing that
one particular order or clock fails. -/
theorem impossible {env : JobSchedule.Environment} {t : Trace}
    (post : t.issued i = some e)
    (never : ∀ ready done, ¬ Invoke (env.dispatch e.target) (env.initial e.target)
      ready e.job done) : ¬ RunJobs env t := by
  intro schedule
  obtain ⟨_,_,_,_,_,_,_,job⟩ := schedule.admittedLater post
  cases job with
  | run _ _ _ _ _ invoke => exact never _ _ invoke

private theorem repeat_exit {σ β : Type} {body : σ → Program (σ ⊕ β)} {state : σ}
    {out : Outcome β} (steps : Repeats δ h state body final out) :
    ∃ start x, Runs δ start (body x) final (out.map Sum.inr) := by
  induction steps using Repeats.rec
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ => True) with
  | stop run _ => exact ⟨_,_,run⟩
  | abrupt run _ => exact ⟨_,_,run⟩
  | more _ _ _ ih => exact ih
  | _ => trivial

def forever : Program Unit := Program.repeatFrom () fun _ => .done (.inl ())

theorem no_completion : ¬ Runs δ h forever final out := by
  intro run
  obtain ⟨_,_,exit⟩ := repeat_exit (Conventions.repeat_iff.mp run)
  cases out <;> cases exit

/-- An unrestricted theorem quantifying over all scheduled Programs
would be false for the finite big-step job semantics. No choice of host
preparation, cleanup or clock can make this loop return normally. -/
theorem no_universal_schedule {env : JobSchedule.Environment} {t : Trace}
    (post : t.issued i = some (hostEnqueueGenericJob a forever r)) : ¬ RunJobs env t := by
  refine impossible post ?_
  intro ready done invoke
  cases invoke with
  | generic body => exact no_completion body

end Ecma262.Runtime.ScheduleAudit
