module

public import Ecma262.Runtime.ExpressionCoverage.Arrow.Compiler
public import Ecma262.Runtime.ExpressionCoverage.Descent

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Arrow
open Grammar ArrowAudit ParameterAudit

variable {ctx : Context} {k : NT} {x head params body : Node}
    {ts es : Grammar.Stream} {ρ σ : Env} {f : Frame}

theorem concise_below
    (form : Shape k x head params (expression (k == .AsyncArrowFunction) ts ρ es σ f)) :
    Below x (f.node .AssignmentExpression) := by
  have seen : Within x (expression (k == .AsyncArrowFunction) ts ρ es σ f) := by
    cases form
    · exact ⟨[2],rfl⟩
    · exact ⟨[3],rfl⟩
    · exact ⟨[2],rfl⟩
  exact (seen.child (.head _)).position.child (.head _)

/-- A concise expression inherits the outer strictness. Block bodies
can have their own directives and therefore require separate treatment. -/
theorem concise (ih : Smaller ctx x)
    (form : Shape k x head params (expression (k == .AsyncArrowFunction) ts ρ es σ f))
    (p : Input ctx .AssignmentExpression (f.node .AssignmentExpression)) :
    Typed ctx (f.node .AssignmentExpression) :=
  (ih _ (concise_below form)).typed (by decide) (by decide) p

end Ecma262.Runtime.ExpressionCoverage.Arrow
