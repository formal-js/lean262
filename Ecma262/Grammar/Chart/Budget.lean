module

public import Ecma262.Runtime.SourceAgreement.Theorem

@[expose] public section

namespace Ecma262.Grammar.Chart

/-- The exact tree, including restored source, or the rejection proof.
This compares against the former fixed-budget search for every input. -/
theorem sized_eq (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fuel : Nat) :
    totalReadSource c goal args syn src fuel = readAtBudget c goal args syn src fuel := by
  unfold totalReadSource
  split
  · rename_i root
    rcases root with rfl|rfl <;>
      exact Runtime.SourceAgreement.Internal.answer Runtime.SourceAgreement.fixed syn rfl _ _
  · rfl

end Ecma262.Grammar.Chart
