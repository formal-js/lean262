module

public import Ecma262.Grammar.ExpressionErrors

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage
open Grammar

/-- StringValue occurs in the identifier early errors even if the
binding contributes no names to any enclosing declaration list. -/
theorem bindingChecks {strict goal json : Bool} {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
    (ok : ExpressionErrors.checkPrimary strict goal json (.production .BindingIdentifier ts ρ xs) = .ok ()) :
    validIdentifier strict goal (.production .BindingIdentifier ts ρ xs) = true ∧
      ∃ name, identifierStringValue (.production .BindingIdentifier ts ρ xs) = some name := by
  cases pass : validIdentifier strict goal (.production .BindingIdentifier ts ρ xs) with
  | false => simp only [ExpressionErrors.checkPrimary,pass] at ok; contradiction
  | true =>
    cases read : identifierStringValue (.production .BindingIdentifier ts ρ xs) with
    | some name => exact ⟨rfl,name,rfl⟩
    | none => simp only [ExpressionErrors.checkPrimary,pass,read] at ok; contradiction

end Ecma262.Runtime.ExpressionCoverage
