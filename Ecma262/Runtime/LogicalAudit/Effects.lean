module

public import Ecma262.Runtime.LogicalAudit.Grammar
public import Ecma262.Runtime.ReferenceRecords.Operators

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LogicalAudit
open ReferenceRecords

variable {δ : Dispatch} {r : Realm} {h final : Heap} {v : Value} {err : Abrupt}
  {lhs rhs test yes no : Evaluation} {x y : Syntax.Expr} {op : Logical}

/-- This formulation distinguishes the two ToBoolean cases from the
exact null-or-undefined test. No abstract equality is used. -/
def takeRight (r : Realm) (v : Value) : Logical → Bool
  | .and => v.toBoolean r.options.web
  | .or => !v.toBoolean r.options.web
  | .coalesce => match v with | .null | .undefined => true | _ => false

theorem needs (r : Realm) (v : Value) (op : Logical) :
    op.needsRight r v = takeRight r v op := by
  cases op <;> cases v <;> rfl

theorem nullish_only : takeRight r v .coalesce = true ↔ v = .null ∨ v = .undefined := by
  cases v <;> simp [takeRight]

/-- Normal and abrupt cases of Evaluation followed by GetValue. -/
theorem value_normal :
    evaluateValue δ r lhs h final (.ok v) ↔
      ∃ mid ref, Runs δ h lhs mid (.ok ref) ∧ valueOf δ r ref mid final (.ok v) :=
  followed_ok

theorem value_abrupt :
    evaluateValue δ r lhs h final (.error err) ↔
      Runs δ h lhs final (.error err) ∨
        ∃ mid ref, Runs δ h lhs mid (.ok ref) ∧ valueOf δ r ref mid final (.error err) :=
  followed_error

/-- Preserve the actual left value on a skipped branch, including signed
zero, NaN and objects which have the [[IsHTMLDDA]] internal slot. -/
def branch (δ : Dispatch) (r : Realm) (lhs : Evaluation) (op : Logical)
    (rhs : Evaluation) : Effect Value :=
  followed (evaluateValue δ r lhs) fun a =>
    if takeRight r a op then evaluateValue δ r rhs else success a

def select (δ : Dispatch) (r : Realm) (test yes no : Evaluation) : Effect Value :=
  followed (evaluateValue δ r test) fun a =>
    evaluateValue δ r (if a.toBoolean r.options.web then yes else no)

def sequence (δ : Dispatch) (r : Realm) (lhs rhs : Evaluation) : Effect Value :=
  followed (evaluateValue δ r lhs) fun _ => evaluateValue δ r rhs

theorem run_branch :
    run δ (logicalExpression r lhs op rhs) = branch δ r lhs op rhs := by
  simp only [logicalExpression,Bind.bind,pure,run_bind,run_eval,run_if,run_done,needs,branch]

theorem run_select :
    run δ (conditional r test yes no) = select δ r test yes no := by
  simp only [conditional,Bind.bind,run_bind,run_eval,select]

theorem run_sequence :
    run δ (comma r lhs rhs) = sequence δ r lhs rhs := by
  simp only [comma,Bind.bind,run_bind,run_eval,sequence]

theorem branch_normal :
    Runs δ h (logicalExpression r lhs op rhs) final (.ok v) ↔
      (evaluateValue δ r lhs h final (.ok v) ∧ takeRight r v op = false) ∨
      ∃ mid a, evaluateValue δ r lhs h mid (.ok a) ∧ takeRight r a op = true ∧
        evaluateValue δ r rhs mid final (.ok v) := by
  change run δ _ h final _ ↔ _
  rw [run_branch,branch,followed_ok]
  constructor
  · rintro ⟨mid,a,left,next⟩
    split at next
    · exact .inr ⟨mid,a,left,by assumption,next⟩
    · obtain ⟨rfl,eq⟩ := next
      cases eq
      exact .inl ⟨left,by simp_all⟩
  · rintro (⟨left,stop⟩ | ⟨mid,a,left,go,right⟩)
    · exact ⟨final,v,left,by rw [stop]; exact ⟨rfl,rfl⟩⟩
    · exact ⟨mid,a,left,by rw [go]; exact right⟩

private theorem stop_error (v : Value) (go : Bool) (f : Effect Value) :
    (if go then f else success v) h final (.error err) ↔
      go = true ∧ f h final (.error err) := by
  cases go <;> simp [success]

theorem branch_abrupt :
    Runs δ h (logicalExpression r lhs op rhs) final (.error err) ↔
      evaluateValue δ r lhs h final (.error err) ∨
      ∃ mid a, evaluateValue δ r lhs h mid (.ok a) ∧ takeRight r a op = true ∧
        evaluateValue δ r rhs mid final (.error err) := by
  change run δ _ h final _ ↔ _
  rw [run_branch,branch,followed_error]
  simp [stop_error]

theorem select_normal :
    Runs δ h (conditional r test yes no) final (.ok v) ↔
      ∃ mid a, evaluateValue δ r test h mid (.ok a) ∧
        evaluateValue δ r (if a.toBoolean r.options.web then yes else no) mid final (.ok v) := by
  change run δ _ h final _ ↔ _
  rw [run_select,select,followed_ok]

theorem select_abrupt :
    Runs δ h (conditional r test yes no) final (.error err) ↔
      evaluateValue δ r test h final (.error err) ∨
      ∃ mid a, evaluateValue δ r test h mid (.ok a) ∧
        evaluateValue δ r (if a.toBoolean r.options.web then yes else no) mid final (.error err) := by
  change run δ _ h final _ ↔ _
  rw [run_select,select,followed_error]

theorem sequence_normal :
    Runs δ h (comma r lhs rhs) final (.ok v) ↔
      ∃ mid a, evaluateValue δ r lhs h mid (.ok a) ∧ evaluateValue δ r rhs mid final (.ok v) := by
  change run δ _ h final _ ↔ _
  rw [run_sequence,sequence,followed_ok]

theorem sequence_abrupt :
    Runs δ h (comma r lhs rhs) final (.error err) ↔
      evaluateValue δ r lhs h final (.error err) ∨
      ∃ mid a, evaluateValue δ r lhs h mid (.ok a) ∧ evaluateValue δ r rhs mid final (.error err) := by
  change run δ _ h final _ ↔ _
  rw [run_sequence,sequence,followed_error]

/-- The existence of a NamedEvaluation operation is represented on the
compiled right expression. The identifier test concerns the left syntax,
independently of the Reference Record returned by Evaluation. -/
def rightValue (δ : Dispatch) (r : Realm) (x y : Syntax.Expr) : Effect Value :=
  match y.named r,x.isIdentifierRef,x.identifier with
  | some named,true,some name => run δ (named (.inl (.str name)))
  | _,_,_ => evaluateValue δ r (y.eval r)

theorem run_right :
    run δ ((y.rhs r).evaluate r x.assignedName) = rightValue δ r x y := by
  simp only [IR.Expr.rhs,IR.Code.rhs,IR.rhsOf,IR.Expr.assignedName,rightValue,IR.Expr.named,
    IR.Expr.eval]
  cases y.code.named r <;> cases x.isIdentifierRef <;> cases x.identifier <;>
    first | rfl | exact run_eval _

def store (δ : Dispatch) (r : Realm) (x : Syntax.Expr) (op : Logical)
    (y : Syntax.Expr) : Effect Value :=
  followed (run δ (x.eval r)) fun ref =>
  followed (ReferenceRecords.get δ r ref) fun (a,post) =>
    if takeRight r a op then
      followed (rightValue δ r x y) fun value =>
      followed (put δ r post value) fun _ => success value
    else success a

theorem run_store :
    run δ (logicalAssign r (x.eval r) x.assignedName op (y.rhs r)) = store δ r x op y := by
  simp only [run_logical,run_right,needs,store]

/-- GetValue updates the public referenced name in the very reference
subsequently used by PutValue. No write occurs on a skipped branch. -/
theorem store_normal :
    Runs δ h (logicalAssign r (x.eval r) x.assignedName op (y.rhs r)) final (.ok v) ↔
    ∃ before ref mid a post, Runs δ h (x.eval r) before (.ok ref) ∧
      ReferenceRecords.get δ r ref before mid (.ok (a,post)) ∧
      ((takeRight r a op = false ∧ final = mid ∧ v = a) ∨
       (takeRight r a op = true ∧ ∃ after, rightValue δ r x y mid after (.ok v) ∧
          put δ r post v after final (.ok ()))) := by
  change run δ _ h final _ ↔ _
  rw [run_store,store]
  simp only [followed_ok]
  constructor
  · rintro ⟨before,ref,left,mid,⟨a,post⟩,read,next⟩
    refine ⟨before,ref,mid,a,post,left,read,?_⟩
    split at next
    · obtain ⟨after,value,right,finish⟩ := followed_ok.mp next
      obtain ⟨written,⟨⟩,write,rfl,eq⟩ := followed_ok.mp finish
      cases eq
      exact .inr ⟨by assumption,after,right,write⟩
    · obtain ⟨rfl,eq⟩ := next
      cases eq
      exact .inl ⟨by simp_all,rfl,rfl⟩
  · rintro ⟨before,ref,mid,a,post,left,read,acts⟩
    refine ⟨before,ref,left,mid,(a,post),read,?_⟩
    rcases acts with ⟨stop,rfl,rfl⟩|⟨go,after,right,write⟩
    · rw [stop]; exact ⟨rfl,rfl⟩
    · rw [go]
      exact followed_ok.mpr ⟨after,v,right,followed_ok.mpr ⟨final,(),write,rfl,rfl⟩⟩

theorem store_abrupt :
    Runs δ h (logicalAssign r (x.eval r) x.assignedName op (y.rhs r)) final (.error err) ↔
      Runs δ h (x.eval r) final (.error err) ∨
      ∃ before ref, Runs δ h (x.eval r) before (.ok ref) ∧
        (ReferenceRecords.get δ r ref before final (.error err) ∨
         ∃ mid a post, ReferenceRecords.get δ r ref before mid (.ok (a,post)) ∧ takeRight r a op = true ∧
           (rightValue δ r x y mid final (.error err) ∨
             ∃ after value, rightValue δ r x y mid after (.ok value) ∧
               put δ r post value after final (.error err))) := by
  change run δ _ h final _ ↔ _
  rw [run_store,store]
  simp [followed_error,Prod.exists,stop_error,success,run]

end Ecma262.Runtime.LogicalAudit
