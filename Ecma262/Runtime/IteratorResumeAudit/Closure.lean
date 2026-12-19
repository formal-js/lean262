module

public import Ecma262.Runtime.ZipAudit.Close
public import Ecma262.Runtime.EnumerationAudit.Results
public import Ecma262.Runtime.CollectionAbruptBase
public import Ecma262.Runtime.PromiseHandlers.Methods
public import Ecma262.Runtime.IteratorConstructors.Creation

@[expose] public section

namespace Ecma262.Runtime.IteratorResumeAudit
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1750000

variable {r initial : Realm} {h m f : Heap} {δ : Dispatch} {obj fn id : ObjectId}
  {c : Cell} {sl : HelperSlots} {state : HelperState} {status : HelperStatus}
  {closing : Bool} {recv v : Value} {args : List Value}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

local notation "dispatch" => ecmaDispatch initial opts host policy

open Enumeration (ResultMethods publish)

abbrev Produced := Option (Value × HelperState)
abbrev Reply := Option (ObjectId × HelperState)

/-- Delegate exactly one closure step. The saved continuation has
the same variant as the invoked algorithm, including at exhaustion. -/
def advance (δ : Dispatch) (r : Realm) : HelperState → Effect Produced
  | .lazy s => followed (run δ (lazyStep r s)) fun answer =>
      success (answer.map fun (v,t) => (v,.lazy t))
  | .zip z => followed (run δ (Zip.step r z)) fun answer =>
      success (answer.map fun (v,t) => (v,.zip t))

theorem run_step (state : HelperState) :
    run δ (helperStep r state) = advance δ r state := by
  cases state <;> simp only [helperStep,advance,Bind.bind,pure,run_bind,run_done]

def result (r : Realm) (x : Value) (done : Bool) : Effect ObjectId := fun h f out =>
  ∃ id, h.objects id = none ∧ f = publish r h id x done ∧ out = .ok id

theorem run_result (basic : ResultMethods δ) (x : Value) (done : Bool) :
    run δ (createIterResultObject r x done) = result r x done := by
  funext h f out
  exact propext (Enumeration.create_iff basic)

def emit (r : Realm) : Produced → Effect Reply
  | none => success none
  | some (v,next) => followed (result r v false) (fun id => success (some (id,next)))

/-- `Cleanup` records both observable lookup and invocation of return
for each open iterator, and the priority and allocation of exceptions. -/
def clean (δ : Dispatch) (r : Realm) (state : HelperState) (x : α) : Effect α :=
  fun h f out => ∃ replies,
    ZipAudit.Cleanup δ r h (.ok x) state.openIterators.reverse replies f out

theorem run_clean (state : HelperState) (x : α) :
    run δ (iteratorCloseAll r state.openIterators (.ok x)) = clean δ r state x := by
  funext h f out
  exact propext (ZipAudit.close_iff _ _)

def closure (δ : Dispatch) (r : Realm) (state : HelperState) (closing : Bool) : Effect Reply :=
  if closing then clean δ r state none else followed (advance δ r state) (emit r)

theorem run_closure (basic : ResultMethods δ) (state : HelperState) (closing : Bool) :
    run δ (runHelperClosure r state closing) = closure δ r state closing := by
  cases closing
  · simp only [runHelperClosure,closure,Bool.false_eq_true,ite_false,Bind.bind,run_bind,run_step]
    apply congrArg (followed _)
    funext answer
    rcases answer with _|⟨x,next⟩ <;> simp only [emit,pure,run_done,run_bind,run_result basic]
  · exact run_clean state none

theorem run_done_result (basic : ResultMethods δ) :
    run δ (helperDone r) = followed (result r .undefined true) (fun id => success (.object id)) := by
  simp only [helperDone,Bind.bind,pure,run_bind,run_result basic,run_done]

/-- The suspension package is created in the saved realm, with both
own result properties in order. No additional work follows the yield. -/
theorem yield_iff (basic : ResultMethods δ) :
    Runs δ h (runHelperClosure r state false) f (.ok (some (id,next))) ↔
    ∃ m v, advance δ r state h m (.ok (some (v,next))) ∧
      m.objects id = none ∧ f = publish r m id v false := by
  change run _ _ _ _ _ ↔ _
  rw [run_closure basic,closure,ite_eq_right (by decide),followed_ok]
  constructor
  · rintro ⟨mid,answer,step,tail⟩
    rcases answer with _|⟨v,s⟩
    · cases tail.2
    obtain ⟨_,_,⟨_,fresh,rfl,eq⟩,rfl,done⟩ := followed_ok.mp tail
    cases eq
    cases done
    exact ⟨_,_,step,fresh,rfl⟩
  · rintro ⟨_,v,step,fresh,rfl⟩
    exact ⟨_,_,step,.inl ⟨_,id,⟨id,fresh,rfl,rfl⟩,rfl,rfl⟩⟩

theorem closure_error (basic : ResultMethods δ) :
    Runs δ h (runHelperClosure r state false) f (.error err) ↔
      advance δ r state h f (.error err) := by
  change run _ _ _ _ _ ↔ _
  rw [run_closure basic,closure,ite_eq_right (by decide),followed_error]
  refine ⟨?_,Or.inl⟩
  rintro (bad|⟨_,ans,_,tail⟩)
  · exact bad
  rcases ans with _|⟨_,_⟩ <;> simp [emit,followed,result,success] at tail


end Ecma262.Runtime.IteratorResumeAudit
