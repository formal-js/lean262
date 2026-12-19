import Ecma262.Runtime.LogicalAudit

namespace Checks.LogicalAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.LogicalAudit

variable {r : Realm} {δ : Dispatch} {obj other : ObjectId} {k a : JSString}
  {h mid changed final : Heap} {err : Abrupt} {value : Value}

private def access (obj : ObjectId) (k : JSString) (strict := true) : Evaluation :=
  .done (ReferenceRecords.property (.object obj) (.string k) none strict)

/-- A failing getter on the discarded comma operand still takes effect. -/
theorem comma_abrupt (rhs : Evaluation)
    (read : Executes δ h (.invoke obj (.get (.str k) (.object obj))) final (.error err)) :
    Runs δ h (comma r (access obj k) rhs) final (.error err) :=
  .step read .done

theorem comma_order
    (first : Executes δ h (.invoke obj (.get (.str k) (.object obj))) mid (.ok value))
    (second : Executes δ mid (.invoke other (.get (.str a) (.object other))) final (.error err)) :
    Runs δ h (comma r (access obj k) (access other a)) final (.error err) :=
  .step first (.step second .done)

theorem only_selected (skip : Evaluation)
    (read : Executes δ h (.invoke obj (.get (.str k) (.object obj))) mid (.ok (.bigint 0)))
    (getNo : Executes δ mid (.invoke other (.get (.str a) (.object other))) final (.ok value)) :
    Runs δ h (conditional r (access obj k) skip (access other a)) final (.ok value) :=
  .step read (.step getNo .done)

/-- The RHS could have thrown, suspended, or called an accessor. This
branch returns the very same negative zero immediately after the read. -/
theorem signed_zero (rhs : AssignmentRhs)
    (read : Executes δ h (.invoke obj (.get (.str k) (.object obj))) final (.ok (.number .negZero))) :
    Runs δ h (logicalAssign r (access obj k) none .and rhs) final (.ok (.number .negZero)) ∧
    Runs δ h (logicalAssign r (access obj k) none .coalesce rhs) final (.ok (.number .negZero)) :=
  ⟨.step read .done,.step read .done⟩

theorem html_dda (web : r.options.web.enabled = true)
    (dda : r.options.web.hasIsHTMLDDA obj = true) (rhs : Evaluation) :
    logicalExpression r (.done (.value (.object obj))) .and rhs = .done (.object obj) ∧
    logicalExpression r (.done (.value (.object obj))) .or rhs = evalValue r rhs ∧
    logicalExpression r (.done (.value (.object obj))) .coalesce rhs = .done (.object obj) := by
  change (if Value.toBoolean r.options.web (.object obj) then evalValue r rhs
      else Program.done (.object obj)) = _ ∧
    (if !Value.toBoolean r.options.web (.object obj) then evalValue r rhs
      else Program.done (.object obj)) = _ ∧ _
  simp only [Value.toBoolean,web,dda]
  exact ⟨rfl,rfl,rfl⟩

theorem setter_rejected
    (read : Executes δ h (.invoke obj (.get (.str k) (.object obj))) mid (.ok .null))
    (rhs : Executes δ mid (.invoke other (.get (.str a) (.object other))) changed (.ok value))
    (write : Executes δ changed (.invoke obj (.set (.str k) value (.object obj))) final (.ok false)) :
    Runs δ h (logicalAssign r (access obj k) none .coalesce (.expression (access other a)))
        final (.error (.fault .typeError)) ∧
    Runs δ h (logicalAssign r (access obj k false) none .coalesce (.expression (access other a)))
        final (.ok value) :=
  ⟨.step read (.step rhs (.step write .done)),.step read (.step rhs (.step write .done))⟩

theorem named_throws {env : EnvId} {x y : Syntax.Expr} {make : (Key ⊕ PrivateName) → Program Value}
    (left : Runs δ h (x.eval r) mid (.ok (.ref ⟨.binding env k,true⟩)))
    (id : x.isIdentifierRef = true) (name : x.identifier = some k)
    (anon : y.named r = some make)
    (read : Runs δ mid (getBindingValue env k true) changed (.ok .undefined))
    (failure : Runs δ changed (make (.inl (.str k))) final (.error err)) :
    Runs δ h (logicalAssign r (x.eval r) x.assignedName .or (y.rhs r)) final (.error err) := by
  refine store_abrupt.mpr (.inr ⟨mid,_,left,.inr ⟨changed,.undefined,
    .ref ⟨.binding env k,true⟩,?_,rfl,.inl ?_⟩⟩)
  · rw [ReferenceRecords.get,ReferenceRecords.followed_ok]
    exact ⟨changed,.undefined,EnvironmentRecords.read_value_iff.mp read,rfl,rfl⟩
  · rw [infer_name id name anon]
    exact failure

theorem no_reference (b : Binary) (x y : Syntax.Expr) (ref : Reference) :
    ¬Runs δ h ((valueExpr (b.code x y)).eval r) final (.ok (.ref ref)) := by
  change ¬ReferenceRecords.run δ _ h final _
  rw [binary_result]
  exact id

theorem reject_legacy_call (cfg : Grammar.Config) (legacy tail : Bool) (op : Logical)
    (lhs : IR.Code) (y : Syntax.Expr) :
    Syntax.production r cfg legacy .AssignmentExpression
      [.expression {code := lhs,target := .webCompat},.word ((Binary.store op).text),
        .expression y] tail = .error .syntaxError := by
  cases op <;> rfl

end Checks.LogicalAudit
