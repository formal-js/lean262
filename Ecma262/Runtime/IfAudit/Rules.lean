module

public import Ecma262.Runtime.Statement
public import Ecma262.Runtime.ReferenceRecords.Access
import Ecma262.Runtime.IfAudit.Compiler

@[expose] public section

/-! The meaning of an IfStatement in terms of the effects of its test and arms. -/

namespace Ecma262.Runtime.IfAudit
open ReferenceRecords

variable {δ : Dispatch} {r : Realm} {expr : Evaluation} {yes : Statement} {no : Option Statement}
    {h final : Heap} {out : Outcome Completion}

/-- Empty is filled even on an outward break or continue. Explicit
abrupt values and VM-level failures pass through the statement. -/
def selected (δ : Dispatch) : Option Statement → Effect Completion
  | none => success (.normal (some .undefined))
  | some stmt => followed (run δ stmt) fun c => success (c.updateEmpty .undefined)

def execute (δ : Dispatch) (r : Realm) (expr : Evaluation)
    (yes : Statement) (no : Option Statement) : Effect Completion :=
  followed (evaluateValue δ r expr) fun value =>
    selected δ (if value.toBoolean r.options.web then some yes else no)

theorem run_if :
    run δ (ifStatement r expr yes (no.getD emptyStatement)) = execute δ r expr yes no := by
  simp only [ifStatement,Bind.bind,pure,run_bind,run_eval,run_done,execute]
  congr 1
  funext value
  split
  · rfl
  · cases no with
    | none =>
      rw [Option.getD_none,show run δ emptyStatement = success (.normal none) from run_done _]
      exact followed_success _ _
    | some => rfl

theorem selected_iff {which : Option Statement} :
    selected δ which h final out ↔
      (which = none ∧ final = h ∧ out = .ok (.normal (some .undefined))) ∨
      ∃ stmt result, which = some stmt ∧ Runs δ h stmt final result ∧
        out = result.map (fun c => c.updateEmpty .undefined) := by
  cases which with
  | none => simp [selected,success]
  | some stmt =>
    simp only [selected,reduceCtorEq,false_and,false_or,Option.some.injEq]
    constructor
    · rintro (⟨_,_,ran,rfl,rfl⟩|⟨_,failed,rfl⟩)
      · exact ⟨_,_,rfl,ran,rfl⟩
      · exact ⟨_,_,rfl,failed,rfl⟩
    · rintro ⟨_,(_|_),rfl,ran,rfl⟩
      · exact .inr ⟨_,ran,rfl⟩
      · exact .inl ⟨_,_,ran,rfl,rfl⟩

/-- Evaluation and GetValue are distinct abrupt exits. The test heap
after both steps is exactly the starting heap for the selected arm. -/
theorem evaluation_iff :
    Runs δ h (ifStatement r expr yes (no.getD emptyStatement)) final out ↔
      (∃ err, Runs δ h expr final (.error err) ∧ out = .error err) ∨
      ∃ intermediate ref, Runs δ h expr intermediate (.ok ref) ∧
        ((∃ err, Runs δ intermediate (getValue r ref) final (.error err) ∧ out = .error err) ∨
        ∃ tested v, Runs δ intermediate (getValue r ref) tested (.ok v) ∧
          selected δ (if v.toBoolean r.options.web then some yes else no) tested final out) := by
  change run δ _ _ _ _ ↔ _
  rw [run_if,execute,evaluateValue,ArgumentAudit.followed_assoc]
  simp only [followed,←run_value,run]
  grind

theorem has_result (ok : Runs δ h (ifStatement r expr yes (no.getD emptyStatement))
    final (.ok answer)) : ∃ v, answer.value = some v := by
  change run δ _ _ _ _ at ok
  rw [run_if,execute,followed_ok] at ok
  obtain ⟨_,_,_,selectedRun⟩ := ok
  rcases selected_iff.mp selectedRun with ⟨_,_,eq⟩|⟨_,(_|c),_,_,eq⟩ <;> cases eq
  · exact ⟨_,rfl⟩
  · exact ⟨_,Completion.update_fills ..⟩

end Ecma262.Runtime.IfAudit
