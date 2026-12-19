module

public import Ecma262.Runtime.AsyncFromSyncAudit.Failures
public import Ecma262.Runtime.AsyncFromSyncAudit.Registration
public import Ecma262.Runtime.JobCallback.Laws

@[expose] public section

namespace Ecma262.Runtime.AsyncFromSyncAudit
open PromiseAudit PromiseAudit.States
open Enumeration (publish hasDone)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {h mid f : Heap} {r caller : Realm} {fn obj : ObjectId}
    {opts : ScriptSyntax.Options} {cap : PromiseCapability} {id : RecordId}
    {it : IteratorRecord} {done : Bool}

def reaction (cap : PromiseCapability) (reject : Bool) (fn : ObjectId) (v : Value) : PromiseJob :=
  .reaction ⟨some cap,reject,some ⟨fn,none⟩⟩ v

theorem unwrap (handler : Code r h fn (.promiseClosure (.unwrap done))) (v : Value)
    (free : h.objects obj = none) :
    Runs (ecmaDispatch caller opts) h (call (.object fn) .undefined [v])
      (publish r h obj v done) (.ok (.object obj)) := by
  apply (handler.call_iff _ _).mpr
  apply active_normal.mpr
  refine ⟨publish r (entered r fn h) obj v done,?_,rfl⟩
  exact Runs.bind_normal (k := fun x => .done (Value.object x))
    (ContainerIterators.result caller opts {} none (h := entered r fn h) free r v done) .done

theorem fulfillment (handler : Code r h fn (.promiseClosure (.unwrap done))) (v : Value)
    (ready : Cap r h cap id) (ordinary : NoThen r h) (free : h.objects obj = none) :
    let mid := publish r h obj v done
    let last := delivered r mid cap.promise id false (.object obj)
    Runs (ecmaDispatch caller opts) h (runPromiseJob r (reaction cap false fn v)) last
      (.ok (some .undefined)) ∧ last.objects obj = some (hasDone r v done) ∧
    last.objects cap.promise = some (plain r (.fulfilled (.object obj))) ∧ Spent last id ∧
    last.promiseJobs = h.promiseJobs := by
  intro mid last
  let δ := ecmaDispatch caller opts
  have job : Runs δ h (hostCallJobCallback r.browser ⟨fn,none⟩ .undefined [v]) mid (.ok (.object obj)) :=
    (JobCallback.unchanged_call rfl (fun _ => rfl)).mpr (unwrap handler v free)
  have frame := publish_extends free r v done
  have apart := (ContainerIterators.decidedFresh free ready.pending).symm
  have result : mid.objects obj = some (hasDone r v done) := Heap.get_set _ _ _
  have resolve : Runs δ mid (call (.object cap.resolve) .undefined [.object obj]) last (.ok .undefined) :=
    (ready.keep frame).resolveResult (ordinary.keep frame) result apart
  obtain ⟨cell,spent,other,_,jobs,_⟩ := delivered_at r mid cap.promise id false (.object obj)
  exact ⟨Runs.bind_normal job.capture (Runs.bind_normal resolve .done),
    (other _ apart).trans result,cell,spent,jobs⟩

def cleanup (r : Realm) (it : IteratorRecord) : Program (Option Value) := do
  let some method ← getMethod r (.object it.iterator) (key "return") | return none
  let answer ← call (.object method) (.object it.iterator)
  return some (← Program.done answer)

/-- Cleanup is attempted for its effects, including a throwing getter,
a throwing method and a non-object return. None replaces the reason. -/
theorem close_effect (reason : Value) (out : Outcome Value) :
    Runs δ h (asyncCloseIterator r it reason) f out ↔
      (∃ report, Runs δ h (cleanup r it) f report) ∧ out = .error (.thrown reason) := by
  change Runs δ h (Program.bind (cleanup r it).capture
    (fun _ => Program.fail (.thrown reason))) f out ↔ _
  constructor
  · intro run
    rcases Conventions.question_iff.mp run with ⟨_,_,work,last⟩|⟨_,bad,_⟩
    · cases last
      obtain ⟨_,_,result⟩ := ArgumentAudit.captured work
      exact ⟨⟨_,result⟩,rfl⟩
    · obtain ⟨_,eq,_⟩ := ArgumentAudit.captured bad
      contradiction
  · rintro ⟨⟨_,work⟩,rfl⟩
    exact Runs.bind_normal work.capture .done

theorem close_call (handler : Code r h fn (.promiseClosure (.closeIterator it))) (reason : Value)
    (attempted : Runs (ecmaDispatch caller opts) (entered r fn h) (cleanup r it) mid report) :
    Runs (ecmaDispatch caller opts) h (call (.object fn) .undefined [reason])
      {mid with contexts := h.contexts} (.error (.thrown reason)) := by
  apply (handler.call_iff _ _).mpr
  have err : Runs (ecmaDispatch caller opts) (entered r fn h) (asyncCloseIterator r it reason)
      mid (.error (.thrown reason)) := (close_effect _ _).mpr ⟨⟨_,attempted⟩,rfl⟩
  exact withContext_restores _ _ _ _ _ _ (err.expose_thrown r)

theorem rejection (handler : Code r h fn (.promiseClosure (.closeIterator it))) (reason : Value)
    (attempted : Runs (ecmaDispatch caller opts) (entered r fn h) (cleanup r it) mid report)
    (ready : Cap r mid cap id) :
    let prior := {mid with contexts := h.contexts}
    let last := delivered r prior cap.promise id true reason
    Runs (ecmaDispatch caller opts) h (runPromiseJob r (reaction cap true fn reason)) last
      (.ok (some .undefined)) ∧ last.objects cap.promise = some (plain r (.rejected reason)) ∧
      Spent last id ∧ last.promiseJobs = mid.promiseJobs := by
  intro prior last
  have job : Runs (ecmaDispatch caller opts) h
      (hostCallJobCallback r.browser ⟨fn,none⟩ .undefined [reason]) prior (.error (.thrown reason)) :=
    (JobCallback.unchanged_call rfl (fun _ => rfl)).mpr (close_call handler reason attempted)
  have still : Cap r prior cap id :=
    ready.keep (show Extends mid prior from ⟨fun _ _ x => x,fun _ _ x => x⟩)
  have reject := still.reject (caller := caller) (opts := opts) reason
  obtain ⟨cell,spent,_,_,jobs,_⟩ := delivered_at r prior cap.promise id true reason
  exact ⟨Runs.bind_normal job.capture (Runs.bind_normal .done (Runs.bind_normal reject .done)),
    cell,spent,jobs⟩

theorem implicit_thrower (ready : Cap r h cap id) (reason : Value) (current : Realm) :
    Runs (ecmaDispatch caller opts) h
      (runPromiseJob current (.reaction ⟨some cap,true,none⟩ reason))
      (delivered r h cap.promise id true reason) (.ok (some .undefined)) := by
  have reject := ready.reject (caller := caller) (opts := opts) reason
  exact Runs.bind_normal .done (Runs.bind_normal .done (Runs.bind_normal reject .done))

end Ecma262.Runtime.AsyncFromSyncAudit
