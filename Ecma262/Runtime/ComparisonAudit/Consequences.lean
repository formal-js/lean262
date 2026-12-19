module

public import Ecma262.Runtime.ComparisonAudit.Derivation

@[expose] public section

namespace Ecma262.Runtime.ComparisonAudit
open ReferenceRecords ValueDomain.CompareAudit

variable {δ : Dispatch} {r : Realm} {h f : Heap} {fn target : ObjectId} {v : Value}
  {cell : Cell} {out : Outcome Bool} {receiver : Value} {args : List Value}

/-- OrdinaryHasInstance restarts the full operator on a bound target.
The incoming instance is preserved, including when it is primitive. -/
theorem bound_iff (present : h.objects fn = some cell) (callable : cell.callable = true)
    (bound : cell.flavor = .bound target receiver args) :
    Runs δ h (ordinaryHasInstance r (.object fn) v) f out ↔
      Runs δ h (instanceOfOperator r v (.object target)) f out := by
  have hop : ∀ {m z}, inspect δ r v (.object fn,false) h m z ↔
      success (.inl (.object target,true)) h m z := by
    intro m z
    rw [inspect,fallback,callable_at present,callable,ite_eq_left rfl,expectObject,
        followed_success,object_at present,ordinary,bound]
  change run δ _ _ _ _ ↔ run δ _ _ _ _
  rw [run_ordinary,run_instanceof]
  constructor
  · intro p
    cases p with
    | abrupt step => cases (hop.mp step).2
    | result step => cases (hop.mp step).2
    | bound step next =>
      obtain ⟨rfl,eq⟩ := hop.mp step
      cases eq
      exact next
  · intro p
    exact .bound (hop.mpr ⟨rfl,rfl⟩) p

theorem primitive_instance (primitive : ∀ id, v ≠ .object id) :
    run δ (instanceOfOperator r receiver v) = ReferenceRecords.failure .typeError ∧
    run δ (ordinaryHasInstance r v receiver) = success false := by
  have custom : inspect δ r receiver (v,true) = ReferenceRecords.failure .typeError := by
    cases v <;> first | rfl | exact absurd rfl (primitive _)
  have normal : inspect δ r receiver (v,false) = success (.inr false) := by
    rw [inspect,fallback]
    have null : slot Cell.callable v = success false := by
      cases v <;> first | rfl | exact absurd rfl (primitive _)
    rw [null,followed_success]
    rfl
  rw [run_instanceof,run_ordinary]
  constructor
  · funext h f out
    apply propext
    constructor
    · intro it
      cases it with
      | abrupt step => rw [custom] at step; cases step.2; exact ⟨step.1,rfl⟩
      | result step | bound step _ => rw [custom] at step; cases step.2
    · rintro ⟨rfl,rfl⟩
      exact .abrupt (by rw [custom]; exact ⟨rfl,rfl⟩)
  · funext h f out
    apply propext
    constructor
    · intro it
      cases it with
      | abrupt step | bound step _ => rw [normal] at step; cases step.2
      | result step =>
        rw [normal] at step
        cases step.2
        exact ⟨step.1,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact .result (by rw [normal]; exact ⟨rfl,rfl⟩)

theorem strict_symm (x y : Value) : x.isStrictlyEqual y = y.isStrictlyEqual x := by
  cases x <;> cases y <;> simp [Value.isStrictlyEqual,Value.sameValue,Number.equal,
    Number.sameValueZero,Number.sameValue,eq_comm,Bool.and_comm]

/-- Changing only the argument order of the equality helper has no
observable effect, including for objects and host-defined HTMLDDA. The
separate ordered Evaluation and GetValue steps may never be swapped. -/
theorem equality_helpers (δ : Dispatch) (r : Realm) (x y : Value) :
    action δ r x .equal y = action δ r y .equal x ∧
    action δ r x .notEqual y = action δ r y .notEqual x ∧
    action δ r x .strict y = action δ r y .strict x ∧
    action δ r x .notStrict y = action δ r y .notStrict x := by
  unfold action
  rw [loose_symmetric δ r y x,strict_symm y x]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Ecma262.Runtime.ComparisonAudit
