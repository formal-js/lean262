module

public import Ecma262.Runtime.AssignmentAudit.Names
public import Ecma262.Runtime.AssignmentAudit.Calls

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AssignmentAudit
open Grammar Grammar.ASI ScriptSyntax LogicalAudit

private theorem single {ts : Stream} {ρ : Env} {xs : List Node} {x : Node}
    (h : Refines c (.production .AssignmentExpression ts ρ xs) out) (eq : xs = [x]) :
    ∃ y, out = .production .AssignmentExpression ts ρ [y] ∧ Refines c x y := by
  cases h with
  | unchanged => subst xs; exact ⟨_,rfl,.unchanged⟩
  | production kids =>
    subst xs
    cases kids with
    | cons l t => cases t; exact ⟨_,rfl,l⟩
  | @assignment _ before after _ _ _ _ _ _ site =>
    cases before with
    | cons => simp [Supplemental.assignmentContext] at site
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      obtain ⟨_,rfl⟩ := eq
      simp [Supplemental.assignmentContext] at site

/-- Classification of the generated AssignmentExpression goal after
supplemental parsing and restoration of written spans. The four inherited
rows pass through the entire child expression including its target,
identifier and NamedEvaluation metadata. The remaining five rows carry
the compiler and finite-execution specification in Meaning. -/
theorem parse (d : Parse c .AssignmentExpression args ts)
    (step : FullyRefines c (root d) out) (mask : List Bool) :
    (∃ k ∈ [NT.ConditionalExpression,.YieldExpression,.ArrowFunction,.AsyncArrowFunction],
      ∃ x y ρ, root d = .production .AssignmentExpression ts ρ [x] ∧
        FullyRefines c x y ∧ (restoreSpans mask y).symbol = some k ∧
        restoreSpans mask out = .production .AssignmentExpression (written mask ts) ρ
          [restoreSpans mask y] ∧
        ∀ (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (tail : Bool)
            (expr : Syntax.Expr),
          compile r opts (restoreSpans mask y) (0::path) cfg tail = .ok (.expr expr) →
          compile r opts (restoreSpans mask out) path cfg tail = .ok (.expr expr)) ∨
    (∃ lhs op rhs kind ρ a b,
      root d = tree ts ρ lhs op rhs ∧ Form lhs op rhs kind ∧
      out = tree ts ρ a op b ∧ Replacement c ρ lhs op rhs kind a b ∧
      let x := restoreSpans mask a
      let tok := restoreSpans (middleMask mask a) op
      let y := restoreSpans (rightMask mask a op) b
      restoreSpans mask out = tree (written mask ts) ρ x tok y ∧
      Meaning kind (written mask ts) ρ x tok y) := by
  rcases generated d with ⟨k,member,x,eq,sym⟩ | ⟨lhs,op,rhs,kind,ρ,raw,form⟩
  · have initial : ∃ ρ, root d = .production .AssignmentExpression ts ρ [x] := by
      cases d with
      | call _ _ sub _ next =>
        cases next
        exact ⟨_,congrArg (Node.production .AssignmentExpression _ _) eq⟩
    obtain ⟨ρ,raw⟩ := initial
    rw [raw] at step
    obtain ⟨y,rfl,h⟩ := single step.refines rfl
    have done := ((Supplemental.complete_iff _).mp step.complete).2 y (by simp [Node.children])
    refine .inl ⟨k,member,x,y,ρ,raw,⟨h,done⟩,(restored_symbol ..).trans
      (h.symbol.symm.trans sym),rfl,?_⟩
    intro r opts cfg path tail expr child
    change compile r opts (.production .AssignmentExpression (written mask ts) ρ
      [restoreSpans mask y]) path cfg tail = _
    apply compile_chain (by decide)
    cases tail <;> exact child
  · rw [raw] at step
    obtain ⟨a,b,rfl,change⟩ := form.refined step
    exact .inr ⟨_,_,_,_,_,_,_,raw,form,rfl,change,rfl,restored_meaning form change mask⟩

end Ecma262.Runtime.AssignmentAudit
