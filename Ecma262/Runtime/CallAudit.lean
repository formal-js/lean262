module

public import Ecma262.Runtime.CallAudit.Chained
public import Ecma262.Runtime.CallAudit.Dispatch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.CallAudit
open Grammar ReferenceRecords

variable {δ : Dispatch} {r : Realm} {c : Config} {tail legacy strict s : Bool}
    {x : Syntax.Expr} {items : List IR.Arg} {args : Arguments}
    {id : EnvId} {h first read ready final : Heap} {callee : Evaluation}
    {result : Outcome Value} {actual : List Value} {v : Value}

/-- The translated part has the prescribed assignment-target classification,
and its entire execution relation agrees, including all abrupt results. -/
def Corresponds (δ : Dispatch) (r : Realm) (tr : Syntax.Translation Syntax.Part)
    (kind : Syntax.Target) (action : Effect Value) : Prop :=
  ∃ e, tr = .ok (.expression e) ∧ e.target = kind ∧ run δ (e.eval r) = valueResult action

theorem callExpr_correct :
    Corresponds δ r (Syntax.callExpr r c legacy tail x items) (target r c legacy)
      (call δ r c.strict tail (x.eval r) (argumentListEvaluation r (IR.Arg.denoteAll r items))) :=
  ⟨_,callExpr ..,rfl,run_evaluate _⟩

/-- The supplemental production and its raw cover carry the same
translated children. The one-child CallExpression preserves the result. -/
theorem cover_production :
    let parts := [Syntax.Part.expression x, .arguments items]
    let tr := Syntax.callExpr r c legacy tail x items
    Syntax.production r c legacy .CoverCallExpressionAndAsyncArrowHead parts tail = tr ∧
    Syntax.production r c legacy .CallMemberExpression parts tail = tr ∧
    Syntax.production r c legacy .CallExpression
      [.expression (translated r c legacy tail x items)] tail = tr :=
  ⟨rfl,rfl,rfl⟩

theorem recursive_production (shape : Returns δ (x.eval r) CallResult) :
    Corresponds δ r (Syntax.production r c legacy .CallExpression
      [.expression x,.arguments items] tail) (target r c legacy)
      (followed (run δ (x.eval r)) fun source =>
        followed (valueOf δ r source) fun fn =>
          ordinary δ fn source (argumentListEvaluation r (IR.Arg.denoteAll r items)) tail) :=
  ⟨_,callExpr ..,rfl,chained shape⟩

private theorem construction (e : Syntax.Expr) (args : Arguments)
    (meaning : e.eval r = (do return .value (← evaluateNew r (x.eval r) args))) (kind : e.target = .invalid) :
    Corresponds δ r (.ok (.expression e)) .invalid (newObject δ r (x.eval r) args) := by
  refine ⟨e,rfl,kind,?_⟩
  rw [meaning]
  simp only [Bind.bind,pure,run_bind,run_done,run_new,valueResult]

theorem new_productions :
    Corresponds δ r (Syntax.production r c legacy .NewExpression
      [.word [110,101,119],.expression x] tail) .invalid
      (followed (evaluateValue δ r (x.eval r)) (fun ctor => construct δ ctor [])) ∧
    Corresponds δ r (Syntax.production r c legacy .MemberExpression
      [.word [110,101,119],.expression x,.arguments items] tail) .invalid
      (newObject δ r (x.eval r) (argumentListEvaluation r (IR.Arg.denoteAll r items))) := by
  rw [← no_arguments]
  exact ⟨construction _ _ rfl rfl,construction _ _ rfl rfl⟩

/-- Removing IsIdentifierRef for a parenthesized expression does not
remove the reference or suppress direct eval. -/
theorem parenthesized :
    Syntax.production r c legacy .ParenthesizedExpression
      [.word [40],.expression x,.word [41]] tail =
      .ok (.expression {x with isIdentifierRef := false}) ∧
    Syntax.callExpr r c legacy tail {x with isIdentifierRef := false} items =
      Syntax.callExpr r c legacy tail x items :=
  ⟨rfl,rfl⟩

def targetOf : AssignmentTargetType → Syntax.Target
  | .simple => .simple
  | .webCompat => .webCompat
  | .invalid => .invalid

theorem static_target (ts part : Stream) (env inner : Env) (xs : List Node) (f : Node) :
    let classify := fun children => targetOf (assignmentTargetType c.strict (r.browser || legacy)
      (.production .CallExpression ts env children))
    classify [.production .CoverCallExpressionAndAsyncArrowHead part inner xs] =
      target r c legacy ∧
    classify [.production .CallMemberExpression part inner xs] = target r c legacy ∧
    classify [f,.production .Arguments part inner xs] = target r c legacy := by
  have agree : targetOf (ExpressionErrors.callTarget c.strict (r.browser || legacy)) =
      target r c legacy := by
    unfold target ExpressionErrors.callTarget
    split <;> rfl
  exact ⟨agree,agree,agree⟩

/-- Exactly the covering child receives the enclosing position. The
member callee, inner recursive callee and constructor do not. -/
theorem tail_positions (q f a : Node) :
    Tail.child .CallExpression [q] 0 = true ∧
    Tail.child .CoverCallExpressionAndAsyncArrowHead [f,a] 0 = false ∧
    Tail.child .CallMemberExpression [f,a] 0 = false ∧
    Tail.child .CallExpression [f,a] 0 = false ∧
    Tail.child .CallExpression [f,a] 1 = false ∧
    Tail.child .NewExpression [q,f] 1 = false ∧
    Tail.child .MemberExpression [q,f,a] 1 = false ∧
    Tail.child .MemberExpression [q,f,a] 2 = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem direct_binding
    (resolve : Runs δ h callee first (.ok (.ref ⟨.binding id (lit "eval"),s⟩)))
    (lookup : Runs δ first (getValue r (.ref ⟨.binding id (lit "eval"),s⟩))
      read (.ok (.object r.evalFunction)))
    (arguments : Runs δ read args ready (.ok actual))
    (finish : directArgs δ r strict actual ready final result) :
    Runs δ h (evaluate r strict tail callee args) final (result.map Operand.value) := by
  apply evaluation_iff.mpr
  refine .inr ⟨_,_,resolve,.inr ⟨_,_,lookup,_,?_,rfl⟩⟩
  have test : direct r (.ref ⟨.binding id (lit "eval"),s⟩) (.object r.evalFunction) = true :=
    direct_iff.mpr ⟨⟨_,rfl,rfl,rfl⟩,rfl⟩
  rw [after,test,ite_eq_left rfl]
  exact .inl ⟨_,_,arguments,finish⟩

theorem empty_spread {spread : Evaluation}
    (resolve : Runs δ h callee first (.ok (.ref ⟨.binding id (lit "eval"),s⟩)))
    (lookup : Runs δ first (getValue r (.ref ⟨.binding id (lit "eval"),s⟩))
      read (.ok (.object r.evalFunction)))
    (empty : Runs δ read (argumentListEvaluation r [.spread spread]) ready (.ok [])) :
    Runs δ h (evaluate r strict tail callee (argumentListEvaluation r [.spread spread]))
      ready (.ok (.value .undefined)) :=
  direct_binding (result := .ok .undefined) resolve lookup empty ⟨rfl,rfl⟩

theorem direct_nonempty (initial : Realm) (opts : ScriptSyntax.Options)
    (host : Host) (policy : Option Sort.Policy) :
    let d := ecmaDispatch initial opts host policy
    Runs d h callee first (.ok (.ref ⟨.binding id (lit "eval"),s⟩)) →
    Runs d first (getValue r (.ref ⟨.binding id (lit "eval"),s⟩))
      read (.ok (.object r.evalFunction)) →
    Runs d read args ready (.ok (v :: actual)) →
    Runs d ready (performEval r v strict true opts) final result →
    Runs d h (evaluate r strict tail callee args) final (result.map Operand.value) := by
  intro d resolve lookup arguments run
  apply direct_binding resolve lookup arguments
  rw [directArgs,command_ecma]
  exact run

end Ecma262.Runtime.CallAudit
