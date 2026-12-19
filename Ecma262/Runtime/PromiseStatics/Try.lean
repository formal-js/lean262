module

public import Ecma262.Runtime.PromiseStatics.Resolve

@[expose] public section

namespace Ecma262.Runtime.PromiseStatics
open ReferenceRecords
open ArgumentAudit (inspect)

variable {δ : Dispatch} {h mid final : Heap} {r : Realm}
    {ctor obj : ObjectId} {fn recv value : Value} {args : List Value}
    {c : Cell} {e : Abrupt} {cap : PromiseCapability}

/-- A callback's normal return goes through PromiseResolve, while a
throw goes directly to the new capability's rejection callback. An
internal fault needs a language error object before creating the
capability. The internal return marker is included for arbitrary Dispatch. -/
def after (δ : Dispatch) (r : Realm) (ctor : ObjectId) : Outcome Value → Effect Value
  | .ok x => wrap (resolution δ r ctor x)
  | .error (.thrown reason) => wrap (settle δ r (.object ctor) reason true)
  | .error (.fault reason) =>
    followed (allocate (errorCell (r.errorProto (.native reason)))) fun err =>
      wrap (settle δ r (.object ctor) (.object err) true)
  | .error (.returned v) => fun h final out => final = h ∧ out = .error (.returned v)

def attempt (δ : Dispatch) (r : Realm) (recv fn : Value) (args : List Value) : Effect Value :=
  match recv with
  | .object ctor => inspect (dispatchCall δ fn .undefined args) (after δ r ctor)
  | _ => failure .typeError

theorem try_call :
    run δ (PromiseFn.tryCall r recv fn args) = attempt δ r recv fn args := by
  rw [PromiseAudit.static_try]
  cases recv <;> simp only [ArgumentAudit.expectObject,attempt,followed_success,followed_failure]
  apply congrArg (inspect _)
  funext report
  rcases report with (_|_|_)|v
  all_goals simp only [thrownValue,after,Bind.bind,pure,run_bind,run_done,run_alloc,promise,
    rejected,OperatorsAudit.followed_assoc,followed_success,wrap]
  all_goals first | rfl | skip
  funext start finish result
  simp only [followed,run,EnvironmentRecords.finish_iff,Program.fail]
  grind

theorem try_identity (callbackRun : Runs δ h (call fn .undefined args) mid (.ok (.object obj)))
    (live : mid.objects obj = some c) (brand : c.hasPromiseState = true)
    (read : constructor δ obj mid final (.ok (.object ctor))) :
    Runs δ h (PromiseFn.tryCall r (.object ctor) fn args) final (.ok (.object obj)) := by
  change run δ _ _ _ _
  rw [try_call]
  refine ⟨mid,.ok (.object obj),?_,?_⟩
  · rw [← run_call]; exact callbackRun
  · exact .inl ⟨_,_,⟨_,live,by rw [ite_eq_left brand]; exact .inr (.inl ⟨read,rfl⟩)⟩,rfl,rfl⟩

theorem try_superseded (callbackRun : Runs δ h (call fn .undefined args) mid (.error (.thrown value)))
    (creation : Runs δ mid (newPromiseCapability r (.object ctor)) final (.error e)) :
    Runs δ h (PromiseFn.tryCall r (.object ctor) fn args) final (.error e) := by
  change run δ _ _ _ _
  rw [try_call]
  refine ⟨mid,.error (.thrown value),?_,?_⟩
  · rw [← run_call]; exact callbackRun
  · refine .inr ⟨_,.inl ⟨_,?_,rfl⟩,rfl⟩
    rw [← PromiseAudit.run_capability]; exact creation

theorem reject_superseded {z : Heap}
    (callbackRun : Runs δ h (call fn .undefined args) mid (.error (.thrown value)))
    (creation : Runs δ mid (newPromiseCapability r (.object ctor)) z (.ok cap))
    (rejectRun : method δ cap.reject (.call .undefined [value]) z final (.error e)) :
    Runs δ h (PromiseFn.tryCall r (.object ctor) fn args) final (.error e) := by
  change run δ _ _ _ _
  rw [try_call]
  refine ⟨mid,.error (.thrown value),?_,?_⟩
  · rw [← run_call]; exact callbackRun
  · exact .inr ⟨_,.inr ⟨z,cap,.error e,PromiseAudit.capability_iff.mp creation,rejectRun,rfl⟩,rfl⟩

end Ecma262.Runtime.PromiseStatics
