module

public import Ecma262.Runtime.LogicalAudit.Names

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LogicalAudit
open ReferenceRecords

variable {δ : Dispatch} {r : Realm} {x y : Syntax.Expr} {op : Logical}

/-- Public property assignment at the point after Evaluation of the target.
There is only one conversion of the raw key. Even arbitrary RHS effects
cannot change the key, the receiver for super, or the strictness used
to process a rejected write. The second ToObject can allocate a new box. -/
theorem property_effect (base raw : Value) (recv : Option Value) (strict : Bool) :
    run δ (logicalAssign r (.done (property base raw recv strict)) none op (y.rhs r)) =
      followed (objectFor r base) fun obj =>
      followed (convert δ r raw) fun k =>
      followed (method δ obj (.get k (recv.getD base))) fun a =>
        if takeRight r a op then
          followed (evaluateValue δ r (y.eval r)) fun v =>
          followed (objectFor r base) fun target =>
          followed (method δ target (.set k v (recv.getD base))) fun ok =>
          followed (status strict ok ()) fun _ => success v
        else success a := by
  have rhs : run δ ((y.rhs r).evaluate r none) = evaluateValue δ r (y.eval r) := by
    rw [IR.Expr.rhs_eq]
    cases y.named r <;> exact run_eval _
  simp only [run_logical,run_done,followed_success,property,ReferenceRecords.get,
    Ecma262.Runtime.ReferenceRecords.followed_followed,needs,rhs,put,normalized]

/-- Private names never use ToPropertyKey or a public property method. -/
theorem private_effect (base : Value) (n : PrivateName) (recv : Option Value) (strict : Bool) :
    run δ (logicalAssign r (.done (privateRef base n recv strict)) none op (y.rhs r)) =
      followed (objectFor r base) fun obj =>
      followed (run δ (privateGet obj n)) fun a =>
        if takeRight r a op then
          followed (evaluateValue δ r (y.eval r)) fun v =>
          followed (objectFor r base) fun target =>
          followed (run δ (privateSet target n v)) fun _ => success v
        else success a := by
  have rhs : run δ ((y.rhs r).evaluate r none) = evaluateValue δ r (y.eval r) := by
    rw [IR.Expr.rhs_eq]
    cases y.named r <;> exact run_eval _
  simp only [run_logical,run_done,followed_success,privateRef,ReferenceRecords.get,
    Ecma262.Runtime.ReferenceRecords.followed_followed,needs,rhs,put]

/-- The read and the possible write use the same environment, binding
and strictness. Naming uses the StringValue of the left identifier. -/
theorem binding_effect (env : EnvId) (s : JSString) (strict : Bool)
    (identifier : x.isIdentifierRef = true) (name : x.identifier = some s) :
    run δ (logicalAssign r (.done (.ref ⟨.binding env s,strict⟩)) x.assignedName op (y.rhs r)) =
      followed (fun h => EnvironmentRecords.Read δ h (env,s,strict)) fun a =>
        if takeRight r a op then
          followed (match y.named r with
            | some named => run δ (named (.inl (.str s)))
            | none => evaluateValue δ r (y.eval r)) fun v =>
          followed (run δ (setMutableBinding env s v strict)) fun _ => success v
        else success a := by
  simp only [run_logical,run_done,followed_success,ReferenceRecords.get,Ecma262.Runtime.ReferenceRecords.followed_followed,
    needs,run_right,put,rightValue,identifier,name]
  cases y.named r <;> rfl

/-- A missing binding fails while reading, even for a non-strict
assignment whose PutValue alone could have created a global. -/
theorem unresolved (s : JSString) (strict : Bool) (id : Option JSString) (rhs : AssignmentRhs) :
    run δ (logicalAssign r (.done (.ref ⟨.unresolved s,strict⟩)) id op rhs) =
      failure .referenceError := by
  rw [run_logical,run_done,followed_success]
  exact followed_failure _ _

end Ecma262.Runtime.LogicalAudit
