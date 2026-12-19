import Ecma262.Runtime.ReferenceRecords

namespace Checks.ReferenceRecords
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ReferenceRecords

variable {δ : Dispatch} {r : Realm} {h final : Heap} {n : JSString} {v : Value}
    {strict : Bool} {obj : ObjectId} {i : EnvId} {k : Key}

theorem null_before_key :
    Runs δ h (readOperand r (property .null (.object obj) none strict)) final (.error err) ↔
      final = h ∧ err = .fault .typeError := by
  rw [get_error]
  simp [objectFor,ReferenceRecords.failure]

theorem strict_and_sloppy_set
    (refused : method δ obj (.set k v (.object obj)) h final (.ok false)) (r : Realm) :
    Runs δ h (putValue r (property (.object obj) (keyValue k) none true) v)
        final (.error (.fault .typeError)) ∧
    Runs δ h (putValue r (property (.object obj) (keyValue k) none false) v)
        final (.ok ()) := by
  have key := normalized δ r k
  constructor
  · exact put_error.mpr (.inr ⟨h,obj,⟨rfl,rfl⟩,
      .inr ⟨h,k,by rw [key]; exact ⟨rfl,rfl⟩,.inr ⟨rfl,rfl,refused⟩⟩⟩)
  · exact put_ok.mpr ⟨h,obj,h,k,false,⟨rfl,rfl⟩,by rw [key]; exact ⟨rfl,rfl⟩,refused,.inl rfl⟩

theorem strict_and_sloppy_delete
    (refused : method δ obj (.delete k) h final (.ok false)) (r : Realm) :
    Runs δ h (deleteOperand r (property (.object obj) (keyValue k) none true))
        final (.error (.fault .typeError)) ∧
    Runs δ h (deleteOperand r (property (.object obj) (keyValue k) none false))
        final (.ok false) := by
  constructor
  · exact delete_error.mpr (.inr ⟨h,obj,⟨rfl,rfl⟩,
      .inr ⟨h,k,by rw [normalized]; exact ⟨rfl,rfl⟩,.inr ⟨rfl,rfl,refused⟩⟩⟩)
  · change run δ _ _ _ _
    rw [run_delete]
    simp only [property,ReferenceRecords.delete,objectFor,normalized,followed_success]
    exact followed_ok.mpr ⟨_,false,refused,rfl,rfl⟩

theorem super_delete (base raw actual : Value) :
    Runs δ h (deleteOperand r (property base raw (some actual) strict)) final out ↔
      final = h ∧ out = .error (.fault .referenceError) := by
  change run δ _ _ _ _ ↔ _
  rw [run_delete]; rfl

theorem strict_unresolved :
    Runs δ h (putValue r (.ref ⟨.unresolved n,true⟩) v) final out ↔
      final = h ∧ out = .error (.fault .referenceError) := by
  change run δ _ _ _ _ ↔ _
  rw [run_put]; rfl

theorem assertion_is_not_an_exception :
    ¬ Runs δ h (deleteOperand r (.ref ⟨.unresolved n,true⟩)) final out := by
  change ¬ run δ _ _ _ _
  rw [run_delete]; exact id

theorem typeof_tdz {d : Declarative} (found : h.envs i = some (.declarative d))
    (pending : d.bindings n = some ⟨kind,none⟩) (δ : Dispatch) (r : Realm) (s : Bool) :
    Runs δ h (typeofOperand r (.ref ⟨.unresolved n,s⟩)) h (.ok (lit "undefined")) ∧
    Runs δ h (typeofOperand r (.ref ⟨.binding i n,s⟩)) h (.error (.fault .referenceError)) := by
  refine ⟨.done,?_⟩
  have read : Runs δ h (getValue r (.ref ⟨.binding i n,s⟩)) h (.error (.fault .referenceError)) :=
    read_binding.mpr (.uninitialized found rfl pending)
  simp only [typeofOperand,Bind.bind]
  exact read.bind_abrupt

theorem with_base (found : h.envs i = some (.object ⟨obj,true,outer⟩)) :
    Runs δ h (callReceiver (.ref ⟨.binding i n,strict⟩)) final out ↔
      final = h ∧ out = .ok (.object obj) := by
  change run δ _ _ _ _ ↔ _
  rw [run_receiver]
  simp [receiver,found,Environment.withBaseObject,ObjectEnv.withBaseObject]

theorem web_target (target : Operand) (rhs : AssignmentRhs) :
    Runs δ h (assign r (.done target) true none rhs) final out ↔
      final = h ∧ out = .error (.fault .referenceError) := by
  change run δ _ _ _ _ ↔ _
  rw [run_assign,run_done,followed_success]
  rfl

theorem argument_error_first (failure : Runs δ h args final (.error err)) (tail : Bool) :
    Runs δ h (evaluateCall .null (.value .null) args tail) final (.error err) := by
  change run δ _ _ _ _
  rw [run_evaluateCall]
  simp only [receiver,followed_success]
  exact followed_error.mpr (.inl failure)

theorem receiver_and_stack (args : Arguments) (actual : Value) :
    Runs δ h (evaluateCall (.object obj) (property .null (.string n) (some actual) true)
      args true) final (.ok v) ↔
    ∃ mid values cell, Runs δ h args mid (.ok values) ∧ mid.objects obj = some cell ∧
      cell.callable = true ∧
      method δ obj (.call actual values) {mid with contexts := releaseTop mid.contexts} final (.ok v) :=
  call_property_iff

theorem assignment_before_bad_base {rhs : AssignmentRhs}
    (right : Runs δ h (rhs.evaluate r none) final (.error err)) (raw : Value) :
    Runs δ h (assign r (.done (property .undefined raw none true)) false none rhs)
      final (.error err) := by
  change run δ _ _ _ _
  rw [run_assign,run_done,followed_success]
  exact followed_error.mpr (.inl right)

end Checks.ReferenceRecords
