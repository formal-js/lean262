module

public import Ecma262.Runtime.ComparisonAudit.Instance
public import Ecma262.ValueDomain.CompareAudit.Equality
public import Ecma262.Runtime.Builtins

@[expose] public section

namespace Ecma262.Runtime.ComparisonAudit
open ReferenceRecords ValueDomain.CompareAudit

variable {δ : Dispatch} {r : Realm} {h final : Heap} {lhs rhs : Evaluation}
    {op : ComparisonOp} {out : Outcome Bool}

theorem builtin_instance (fn : ObjectId) (recv : Value) (args : List Value)
    (opts : ScriptSyntax.Options) :
    run δ (builtinCall r fn .functionHasInstance recv args opts) =
      followed (Instance δ r (argument args 0) (recv,false)) fun b => success (.boolean b) := by
  change run δ (Program.bind (ordinaryHasInstance r recv (argument args 0))
    (fun b => .done (Value.boolean b))) = _
  simp only [run_bind,run_ordinary,run_done]

/-- The unordered outcome has no truth value to negate. In particular
neither non-strict inequality accepts an unordered pair. -/
def verdict (wanted : Bool) : Option Bool → Effect Bool
  | none => success false
  | some actual => success (decide (actual = wanted))

theorem verdict_eq (wanted : Bool) :
    (fun result => success (result == some wanted)) = verdict wanted := by
  funext b
  cases b with
  | none => rfl
  | some actual => cases actual <;> cases wanted <;> rfl

/-- §13 comparison algorithms, after both GetValue calls. Equality has
rightValue as its first argument in this revision of ECMA-262. -/
def action (δ : Dispatch) (r : Realm) (x : Value) (op : ComparisonOp)
    (y : Value) : Effect Bool :=
  match op with
  | .lt => followed (less δ r x y true) (verdict true)
  | .gt => followed (less δ r y x false) (verdict true)
  | .le => followed (less δ r y x false) (verdict false)
  | .ge => followed (less δ r x y true) (verdict false)
  | .instanceOf => Instance δ r x (y,true)
  | .member => membership δ r x y
  | .equal => loose δ r y x
  | .notEqual => followed (loose δ r y x) fun b => success (!b)
  | .strict => success (y.isStrictlyEqual x)
  | .notStrict => success (!y.isStrictlyEqual x)

def comparison (δ : Dispatch) (r : Realm) (lhs : Evaluation) (op : ComparisonOp)
    (rhs : Evaluation) : Effect Bool :=
  followed (evaluateValue δ r lhs) fun x =>
  followed (evaluateValue δ r rhs) fun y => action δ r x op y

theorem run_compare (lhs rhs : Evaluation) (op : ComparisonOp) :
    run δ (compareExpression r lhs op rhs) = comparison δ r lhs op rhs := by
  cases op <;> simp only [compareExpression,comparison,action,Bind.bind,pure,run_bind,
    run_eval,run_done,run_less,run_loose,run_instanceof,verdict_eq]
  simp only [membership,run_expect,propertyKey,OperatorsAudit.run_coercion,hasProperty,run_invoke]

/-- The trace is partitioned by the first abrupt completion, preserving
even effects that occurred in a getter before it threw. -/
theorem comparison_error :
    Runs δ h (compareExpression r lhs op rhs) final (.error err) ↔
    Runs δ h lhs final (.error err) ∨
    ∃ h₁ l, Runs δ h lhs h₁ (.ok l) ∧
      (valueOf δ r l h₁ final (.error err) ∨
        ∃ h₂ x, valueOf δ r l h₁ h₂ (.ok x) ∧
          (Runs δ h₂ rhs final (.error err) ∨
            ∃ h₃ v, Runs δ h₂ rhs h₃ (.ok v) ∧
              (valueOf δ r v h₃ final (.error err) ∨
                ∃ h₄ y, valueOf δ r v h₃ h₄ (.ok y) ∧
                  action δ r x op y h₄ final (.error err)))) := by
  change run δ _ h final _ ↔ _
  rw [run_compare]
  simp only [comparison,evaluateValue,OperatorsAudit.followed_assoc]
  simp only [followed_error,run]

theorem comparison_ok :
    Runs δ h (compareExpression r lhs op rhs) final (.ok b) ↔
    ∃ h₁ l, Runs δ h lhs h₁ (.ok l) ∧
    ∃ h₂ x, valueOf δ r l h₁ h₂ (.ok x) ∧
    ∃ h₃ v, Runs δ h₂ rhs h₃ (.ok v) ∧
    ∃ h₄ y, valueOf δ r v h₃ h₄ (.ok y) ∧ action δ r x op y h₄ final (.ok b) := by
  change run δ _ h final _ ↔ _
  rw [run_compare]
  simp only [comparison,evaluateValue,OperatorsAudit.followed_assoc]
  simp only [followed_ok,run]

end Ecma262.Runtime.ComparisonAudit
