module

public import Ecma262.Grammar.Literal

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Weak
open Grammar

/-- Dropping strict mode can lift restrictions on yield, eval, arguments
and future reserved words. The grammar flags and module goal stay fixed. -/
theorem identifier {x : Node} {s t m : Bool} (le : s ≤ t)
    (h : validIdentifier t m x = true) : validIdentifier s m x = true := by
  cases t <;> cases s <;> first | exact h | contradiction | skip
  cases x with
  | production nt span params xs =>
    unfold validIdentifier at *
    cases eq : identifierCodePoints (.production nt span params xs) <;> rw [eq] at h
    · contradiction
    simp only [Id.run, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.and_true,
      Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at h ⊢
    split at h
    · contradiction
    rename_i notYield
    simp only [notYield,Bool.false_and,Bool.false_eq_true,↓reduceIte] at h ⊢
    split at h <;> first | contradiction | skip
    split at h <;> first | contradiction | skip
    split at h <;> first | contradiction | skip
    split <;> first | contradiction | exact h
  | _ => contradiction

end Ecma262.Runtime.ExpressionCoverage.Weak
