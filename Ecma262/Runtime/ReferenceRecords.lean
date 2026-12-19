module

public import Ecma262.Runtime.ReferenceRecords.Update
public import Ecma262.Runtime.ReferenceRecords.Private

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ReferenceRecords

variable {δ : Dispatch} {r : Realm} {h final : Heap} {base raw v : Value}
    {recv : Option Value} {s : Bool}

/-- GetValue hides the post-read Record. Only programs with a later
use of the Reference Record need to retain that component. -/
theorem value_ok :
    Runs δ h (getValue r x) final (.ok v) ↔
      ∃ post, Runs δ h (readOperand r x) final (.ok (v,post)) := by
  change run δ _ _ _ _ ↔ _
  rw [run_value,valueOf,← run_get,followed_ok]
  constructor
  · rintro ⟨_,⟨w,post⟩,read,rfl,eq⟩
    cases eq; exact ⟨post,read⟩
  · rintro ⟨post,read⟩
    exact ⟨_,_,read,rfl,rfl⟩

theorem value_error :
    Runs δ h (getValue r x) final (.error err) ↔
      Runs δ h (readOperand r x) final (.error err) := by
  change run δ _ _ _ _ ↔ _
  rw [run_value,valueOf,← run_get,followed_error]
  simp [success,run]

/-- GetValue may mutate [[ReferencedName]], but no part of the receiver
calculation inspects the mutated key. This also covers environment-based
calls that consult WithBaseObject. -/
theorem receiver_stable (read : Runs δ h (readOperand r source) final (.ok (v,post))) :
    callReceiver post = callReceiver source := by
  rcases source with x|⟨(_|⟨i,n⟩|⟨b,key|priv,recv⟩),s⟩
  case ref.property.inl =>
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := get_ok.mp read
    rfl
  all_goals
    change run δ _ _ _ _ at read
    rw [run_get] at read
    simp only [get,followed_ok,success,failure,Except.ok.injEq,Prod.mk.injEq,reduceCtorEq,
      and_false] at read
  · obtain ⟨_,_,rfl⟩ := read; rfl
  · obtain ⟨_,_,_,_,_,rfl⟩ := read; rfl
  · obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := read; rfl

theorem unresolved_sloppy (ctx : ExecutionContext) :
    run δ (putValue ctx.realm (.ref ⟨.unresolved n,false⟩) v) =
      followed (method δ (getGlobalObject ctx) (.set (.str n) v (.object (getGlobalObject ctx))))
        (fun _ => success ()) := by rw [run_put]; rfl

private theorem status_error :
    status s ok value h final (.error err) ↔
      s = true ∧ ok = false ∧ final = h ∧ err = .fault .typeError := by
  cases s <;> cases ok <;> simp [status,failure,success]

private theorem checked_error {p : Effect Bool} {value : Bool → α} :
    followed p (fun ok => status s ok (value ok)) h final (.error err) ↔
      p h final (.error err) ∨
      (s = true ∧ err = .fault .typeError ∧ p h final (.ok false)) := by
  simp only [followed_error,status_error]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨_,_,step,rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,step⟩
  · rintro ⟨rfl,rfl,step⟩
    exact ⟨_,_,step,rfl,rfl,rfl,rfl⟩

/-- A failed [[Set]] can be an abrupt completion or the normal Boolean
false. Only the latter consults strictness. On a strict false return the
TypeError retains all effects of the internal method. -/
theorem put_error :
    Runs δ h (putValue r (property base raw recv s) v) final (.error err) ↔
      objectFor r base h final (.error err) ∨
      ∃ boxed obj, objectFor r base h boxed (.ok obj) ∧
        (convert δ r raw boxed final (.error err) ∨
          ∃ keyed k, convert δ r raw boxed keyed (.ok k) ∧
            (method δ obj (.set k v (recv.getD base)) keyed final (.error err) ∨
             (s = true ∧ err = .fault .typeError ∧
              method δ obj (.set k v (recv.getD base)) keyed final (.ok false)))) := by
  change run δ _ _ _ _ ↔ _
  rw [run_put]
  simp only [property,put]
  rw [followed_error]
  refine or_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => ?_)
  rw [followed_error]
  exact or_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    checked_error (value := fun _ => ()))

theorem delete_error :
    Runs δ h (deleteOperand r (property base raw none s)) final (.error err) ↔
      objectFor r base h final (.error err) ∨
      ∃ boxed obj, objectFor r base h boxed (.ok obj) ∧
        (convert δ r raw boxed final (.error err) ∨
          ∃ keyed k, convert δ r raw boxed keyed (.ok k) ∧
            (method δ obj (.delete k) keyed final (.error err) ∨
             (s = true ∧ err = .fault .typeError ∧ method δ obj (.delete k) keyed final (.ok false)))) := by
  change run δ _ _ _ _ ↔ _
  rw [run_delete]
  simp only [property,delete]
  rw [followed_error]
  refine or_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => ?_)
  rw [followed_error]
  exact or_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    checked_error (value := fun ok => ok))

private theorem function_at {i : EnvId} {f : FunctionEnv}
    (ctx : EnvironmentRecords.CurrentThis h i (.function f)) {next : EnvId → FunctionEnv → Effect α} :
    withFunction next h final out ↔ next i f h final out := by
  constructor
  · rintro ⟨j,g,⟨ctx',k',head',start',path'⟩,step⟩
    obtain ⟨ctx,k,head,start,path⟩ := ctx
    cases Option.some.inj (head.symm.trans head')
    cases Option.some.inj (start.symm.trans start')
    obtain ⟨rfl,eq⟩ := path.unique path'
    cases eq; exact step
  · exact fun step => ⟨i,f,ctx,step⟩

/-- Under MakeSuperPropertyReference's HasSuperBinding assertion, the
base is precisely the prototype of the selected function's home object.
The raw name and actual this value survive the prototype lookup. -/
theorem super_reference_at {i : EnvId} {f : FunctionEnv} {actual : Value} {c : Cell}
    (ctx : EnvironmentRecords.CurrentThis h i (.function f))
    (found : h.objects f.functionObject = some c) (atHome : c.homeObject = some home) :
    Runs δ h (makeSuperPropertyReference actual raw s) final out ↔
      followed (prototype δ home) (fun b => success (⟨.property b (.inl raw) (some actual),s⟩ :
        Reference)) h final out := by
  change run δ _ _ _ _ ↔ _
  rw [run_superReference,superReference,function_at ctx]
  have super : superBase δ f h = prototype δ home h := by
    funext mid result
    rw [superBase]
    apply propext
    rw [object_at found,atHome]
  simp only [followed,super]

end Ecma262.Runtime.ReferenceRecords
