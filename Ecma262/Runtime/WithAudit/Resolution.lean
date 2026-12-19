module

public import Ecma262.Runtime.WithAudit.Execution

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.WithAudit
open EnvironmentRecords
open ReferenceRecords (run run_receiver receiver)

variable {δ : Dispatch} {r : Realm} {h final : Heap} {id : EnvId} {n : JSString}
    {obj : ObjectId} {saved : ExecutionContext} {rest : ContextStack}
    {strict : Bool} {out : Outcome Reference} {o : ObjectEnv}

@[simp] theorem entered_record :
    (entered h saved rest id obj).envs id = some (.object (record obj saved)) :=
  at_store

theorem entered_top :
    (entered h saved rest id obj).contexts = {saved with lexical := some id} :: rest := rfl

/-- ObjectSearch is the HasBinding derivation carrying each intermediate
heap through HasProperty, Get(%Symbol.unscopables%) and the optional
second Get. A negative result resumes at the *saved* outer environment
in the *post-getter* heap. -/
def resolution (δ : Dispatch) (r : Realm) (id : EnvId) (o : ObjectEnv) (n : JSString)
    (strict : Bool) (h final : Heap) (out : Outcome Reference) : Prop :=
  (ObjectSearch δ r o n h final (.ok true) ∧ out = .ok ⟨.binding id n,strict⟩) ∨
  (∃ mid, ObjectSearch δ r o n h mid (.ok false) ∧
    Lookup δ r n strict mid o.outer final out) ∨
  ∃ err, ObjectSearch δ r o n h final (.error err) ∧ out = .error err

theorem resolution_iff (found : h.envs id = some (.object o)) :
    Lookup δ r n strict h (some id) final out ↔ resolution δ r id o n strict h final out := by
  constructor
  · intro p
    cases p with
    | found entry yes =>
      rw [found] at entry
      cases entry
      exact .inl ⟨object_search_iff.mp yes,rfl⟩
    | outer entry no next =>
      rw [found] at entry
      cases entry
      exact .inr (.inl ⟨_,object_search_iff.mp no,next⟩)
    | abrupt entry bad =>
      rw [found] at entry
      cases entry
      exact .inr (.inr ⟨_,object_search_iff.mp bad,rfl⟩)
  · rintro (⟨yes,rfl⟩|⟨_,no,next⟩|⟨_,bad,rfl⟩)
    · exact .found found (object_search_iff.mpr yes)
    · exact .outer found (object_search_iff.mpr no) next
    · exact .abrupt found (object_search_iff.mpr bad)

theorem resolve_entered :
    Runs δ (entered h saved rest id obj) (resolveBinding n strict) final out ↔
      resolution δ saved.realm id (record obj saved) n strict
        (entered h saved rest id obj) final out := by
  rw [resolve_iff,← resolution_iff entered_record]
  constructor
  · rintro ⟨_,_,head,start,answer⟩
    cases head
    cases start
    exact answer
  · exact fun result => ⟨_,_,rfl,rfl,result⟩

/-- Present unblocked identifiers refer to the Object Environment Record.
The associated call then gets the with object as its receiver. -/
theorem binding_receiver (found : h.envs id = some (.object (record obj saved))) :
    Runs δ h (callReceiver (.ref ⟨.binding id n,strict⟩)) final answer ↔
      final = h ∧ answer = .ok (.object obj) := by
  change run δ _ _ _ _ ↔ _
  rw [run_receiver]
  simp only [receiver,found,Option.some.injEq,exists_eq_left']
  rfl


open ReferenceRecords (run_value valueOf followed followed_success success failure
  run_bind run_done run_raise)
open ArgumentAudit (followed_assoc followed_done)

private theorem object_read (found : h.envs id = some (.object o)) :
    Read δ h (id,n,strict) final answer ↔ Runs δ h (objectGetBinding o n strict) final answer := by
  constructor
  · intro p
    cases p with
    | property entry target get =>
      rw [found] at entry
      cases entry
      cases target
      exact get
    | direct entry target _ | uninitialized entry target _ | absent entry target _
    | indirect entry target _ _ =>
      rw [found] at entry
      cases entry
      contradiction
  · exact fun p => .property found rfl p

/-- GetValue rechecks HasProperty. Between the first search and this
read a proxy or a getter could have deleted the property. In particular,
this read does not repeat the unscopables check. -/
theorem read_binding (found : h.envs id = some (.object o)) :
    Runs δ h (getValue r (.ref ⟨.binding id n,strict⟩)) final answer ↔
      followed (run δ (hasProperty o.object (.str n))) (fun present =>
        if present then run δ (get o.object (.str n))
        else if strict then failure .referenceError else success .undefined) h final answer := by
  change run δ _ _ _ _ ↔ _
  rw [run_value]
  simp only [valueOf,ReferenceRecords.get,followed_assoc,followed_success,followed_done]
  rw [object_read found]
  change run δ _ _ _ _ ↔ _
  have step : run δ (objectGetBinding o n strict) =
      followed (run δ (hasProperty o.object (.str n))) (fun present =>
        if present then run δ (get o.object (.str n))
        else if strict then failure .referenceError else success .undefined) := by
    simp only [objectGetBinding,Bind.bind,pure,run_bind]
    congr 1
    funext flag
    cases flag <;> cases strict <;> simp only [ite_true,Bool.false_eq_true,ite_false,
      run_done,run_raise]
  rw [step]


/-- A with object can supply a call receiver but never supplies the
binding used by a ThisExpression. -/
theorem no_this (obj : ObjectId) (saved : ExecutionContext) :
    (Environment.object (record obj saved)).hasThis = false ∧
    (Environment.object (record obj saved)).withBaseObject = .object obj := ⟨rfl,rfl⟩

end Ecma262.Runtime.WithAudit
