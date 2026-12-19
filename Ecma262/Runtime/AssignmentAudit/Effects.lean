module

public import Ecma262.Runtime.AssignmentAudit.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AssignmentAudit
open Grammar ScriptSyntax LogicalAudit ReferenceRecords

variable {δ : Dispatch} {r : Realm} {x y : Syntax.Expr} {kind : Op}
    {h final : Heap} {value : Value} {err : Abrupt} {b : BinaryOp}

/-- Plain assignment does not read its left operand. Assignment of an
anonymous function may evaluate the right-hand side with an inferred
name. Failure at any stage bypasses all subsequent stages. -/
def simple (δ : Dispatch) (r : Realm) (x y : Syntax.Expr) : Effect Value :=
  followed (run δ (x.eval r)) fun left =>
    if x.target == .webCompat then ReferenceRecords.failure .referenceError else
      followed (rightValue δ r x y) fun v =>
      followed (put δ r left v) fun _ => success v

def Op.effects (δ : Dispatch) (r : Realm) (x y : Syntax.Expr) : Op → Effect Value
  | .plain => simple δ r x y
  | .compound b => OperatorsAudit.compound δ r (x.eval r) (x.target == .webCompat) b (y.eval r)
  | .logical l => LogicalAudit.store δ r x l y

theorem program :
    run δ (kind.program r x y) = kind.effects δ r x y := by
  cases kind with
  | plain => simp only [Op.program,run_assign,run_right,Op.effects,simple]
  | logical => exact run_store
  | compound => exact OperatorsAudit.run_assignment ..

theorem plain_normal (ok : x.target = .simple) :
    Runs δ h (Op.plain.program r x y) final (.ok value) ↔
      ∃ before ref after, Runs δ h (x.eval r) before (.ok ref) ∧
        rightValue δ r x y before after (.ok value) ∧ put δ r ref value after final (.ok ()) := by
  change run δ _ h final _ ↔ _
  rw [program,Op.effects,simple,ok]
  simp only [show (Syntax.Target.simple == .webCompat) = false from rfl,Bool.false_eq_true,ite_false,
    followed_ok,success,Except.ok.injEq,run]
  constructor
  · rintro ⟨before,ref,left,after,v,right,last,⟨⟩,output,rfl,rfl⟩
    exact ⟨_,_,_,left,right,output⟩
  · rintro ⟨before,ref,after,left,right,output⟩
    exact ⟨_,_,left,_,_,right,_,_,output,rfl,rfl⟩

theorem plain_error (ok : x.target = .simple) :
    Runs δ h (Op.plain.program r x y) final (.error err) ↔
      Runs δ h (x.eval r) final (.error err) ∨
      ∃ before ref, Runs δ h (x.eval r) before (.ok ref) ∧
        (rightValue δ r x y before final (.error err) ∨
          ∃ after v, rightValue δ r x y before after (.ok v) ∧
            put δ r ref v after final (.error err)) := by
  change run δ _ h final _ ↔ _
  rw [program,Op.effects,simple,ok]
  simp [followed_error,success,run]

theorem compound_normal (ok : x.target = .simple) :
    Runs δ h ((Op.compound b).program r x y) final (.ok value) ↔
      ∃ before ref read left normalized after right computed,
        Runs δ h (x.eval r) before (.ok ref) ∧
        ReferenceRecords.get δ r ref before read (.ok (left,normalized)) ∧
        evaluateValue δ r (y.eval r) read after (.ok right) ∧
        OperatorsAudit.applyOperator δ r left b right after computed (.ok value) ∧
        put δ r normalized value computed final (.ok ()) := by
  change run δ _ h final _ ↔ _
  rw [program,Op.effects,OperatorsAudit.compound,ok]
  simp only [show (Syntax.Target.simple == .webCompat) = false from rfl,Bool.false_eq_true,
    ite_false,followed_ok,success,Except.ok.injEq,run]
  constructor
  · rintro ⟨before,ref,eval,read,⟨left,post⟩,get,after,right,rhs,computed,v,applyOp,
      last,⟨⟩,write,rfl,rfl⟩
    exact ⟨_,_,_,_,_,_,_,_,eval,get,rhs,applyOp,write⟩
  · rintro ⟨before,ref,read,left,post,after,right,computed,eval,get,rhs,applyOp,write⟩
    exact ⟨_,_,eval,_,(left,post),get,_,_,rhs,_,_,applyOp,_,_,write,rfl,rfl⟩

/-- The legacy exception is possible for simple or compound assignment.
A normal call result produces a ReferenceError on the call's final heap.
An abrupt call result is propagated unchanged, with no RHS evaluation. -/
theorem legacy (compat : x.target = .webCompat) (allowed : kind.allowed x.target = true) :
    run δ (kind.program r x y) =
      followed (run δ (x.eval r)) fun _ => ReferenceRecords.failure .referenceError := by
  rw [program]
  rw [compat] at allowed
  cases kind with
  | logical => contradiction
  | plain => simp [Op.effects,simple,compat]
  | compound => simp [Op.effects,OperatorsAudit.compound,compat]

theorem legacy_error (compat : x.target = .webCompat) (allowed : kind.allowed x.target = true) :
    Runs δ h (kind.program r x y) final (.error err) ↔
      Runs δ h (x.eval r) final (.error err) ∨
      ∃ v, Runs δ h (x.eval r) final (.ok v) ∧ err = .fault .referenceError := by
  change run δ _ h final _ ↔ _
  rw [legacy compat allowed,followed_error]
  simp [run,ReferenceRecords.failure]; grind

/-- Only PutValue converts a raw public property name for =. In
particular ToObject and ToPropertyKey take place after RHS effects. -/
theorem plain_property (base raw : Value) (recv : Option Value) (strict : Bool) :
    run δ (assign r (.done (property base raw recv strict)) false none (y.rhs r)) =
      followed (evaluateValue δ r (y.eval r)) fun v =>
      followed (objectFor r base) fun target =>
      followed (convert δ r raw) fun k =>
      followed (method δ target (.set k v (recv.getD base))) fun ok =>
      followed (status strict ok ()) fun _ => success v := by
  have rhs : run δ ((y.rhs r).evaluate r none) = evaluateValue δ r (y.eval r) := by
    rw [IR.Expr.rhs_eq]
    cases y.named r <;> exact run_eval _
  simp only [run_assign,run_done,followed_success,Bool.false_eq_true,ite_false,rhs,
    property,put,Ecma262.Runtime.ReferenceRecords.followed_followed]

/-- The read converts the key once. Even if the RHS or the binary
operation changes that key object, PutValue sees the updated reference.
The same receiver is passed to both internal methods. -/
theorem compound_property (base raw : Value) (recv : Option Value) (strict : Bool) :
    run δ (compoundAssign r (.done (property base raw recv strict)) false b (y.eval r)) =
      followed (objectFor r base) fun obj =>
      followed (convert δ r raw) fun k =>
      followed (method δ obj (.get k (recv.getD base))) fun a =>
      followed (evaluateValue δ r (y.eval r)) fun rhs =>
      followed (OperatorsAudit.applyOperator δ r a b rhs) fun v =>
      followed (objectFor r base) fun target =>
      followed (method δ target (.set k v (recv.getD base))) fun ok =>
      followed (status strict ok ()) fun _ => success v := by
  simp only [OperatorsAudit.run_assignment,OperatorsAudit.compound,run_done,followed_success,
    Bool.false_eq_true,ite_false,property,ReferenceRecords.get,put,normalized,Ecma262.Runtime.ReferenceRecords.followed_followed]

end Ecma262.Runtime.AssignmentAudit
