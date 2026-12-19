module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.Control

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y root : Node} {ctx : Context}
  {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node}

/-- Refining a cover grammar below one of these nodes does not rewrite
its own row. In particular, ForInOfStatement needs a separate proof. -/
def replaced : List NT := [.PrimaryExpression,.CallExpression,.UnaryExpression,
  .ArrowParameters,.AsyncArrowFunction,.AwaitUsingDeclaration,.AssignmentExpression,
  .ForInOfStatement,.DestructuringAssignmentTarget]

theorem row (p : Retained c k (.production k ts ρ xs)) (syn : LexicalAudit.syntactic k)
    (stable : k ∉ replaced) : ∃ atoms ∈ rows c k, Row c atoms xs := by
  generalize eq : Node.production k ts ρ xs = x at p
  cases p with
  | make lic step mask =>
    obtain ⟨r,mem,f⟩ := layout syn lic
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact ⟨r,mem,StatementAudit.Bindings.project f (StatementAudit.unchanged _) mask⟩
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact ⟨r,mem,StatementAudit.Bindings.project f below mask⟩
    | assignment _ _ context =>
      unfold Supplemental.assignmentContext at context
      have alt := (Bool.and_eq_true_iff.mp context).2
      split at alt <;> first | contradiction | exact False.elim (stable (by decide))
    | _ => exact False.elim (stable (by decide))

end Ecma262.Runtime.ExpressionCoverage.Total
