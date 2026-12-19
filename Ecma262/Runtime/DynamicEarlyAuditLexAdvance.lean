module

public import Ecma262.Runtime.DynamicEarlyAuditEndsPlainCross
public import Ecma262.Runtime.DynamicEarlyAuditLexBoundary
public import Ecma262.Runtime.DynamicEarlyAuditNumeric

@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.LexBoundary
open Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Config} {g : Goal} {src chunk rest more after : Source}

/-- No lexical item in this family can absorb even the first LF of
the wrapper. This includes all escaped spellings of IdentifierStart. -/
theorem before_lf {nt : NT} (ok : Words.allowed false nt)
    (read : lexical c nt (src ++ 10 :: more) after) :
    ∃ left, after = left ++ 10 :: more := by
  obtain ⟨part,parts⟩ := TriviaAudit.suffix (body := [.call nt []]) read
  rcases List.append_eq_append_iff.mp parts with ⟨extra,rfl,e⟩|⟨left,_,e⟩
  · cases extra with
    | nil => exact ⟨[],e.symm⟩
    | cons x xs =>
      obtain ⟨rfl,_⟩ := List.cons.inj e
      rw [parts] at read
      exact (Words.no_cross (src := src) (extra := xs) ok read).elim
  · exact ⟨left,e⟩

/-- The character following a NumericLiteral may be an escape prefix
already present in the fragment. Cancel the entire unconsumed suffix
only after establishing that the candidate cannot cross the LF. -/
theorem advance_number (step : Longest c g src chunk rest)
    (number : lexical c .NumericLiteral (src ++ 10 :: more) (rest ++ 10 :: more)) (after : Source) :
    ¬lexical c .IdentifierStart (rest ++ 10 :: more) after ∧
    ¬lexical c .DecimalDigit (rest ++ 10 :: more) after := by
  have original := step.afterNumber (Numeric.numericLiteral.mp number)
  constructor
  · intro hit
    obtain ⟨left,rfl⟩ := before_lf rfl hit
    exact (original left).1 (Numeric.identifierStart.mp hit)
  · intro hit
    obtain ⟨left,rfl⟩ := before_lf rfl hit
    exact (original left).2 (Numeric.decimalDigit.mp hit)

/-- Only longest-match competition remains a caller obligation. The
goal, matched spelling, numeric side condition and entire suffix are
transported without changing the selected input element. -/
theorem advance_lf (step : Longest c g src chunk rest)
    (bound : ∀ after, lexical c g.nt (src ++ 10 :: more) after →
      (rest ++ 10 :: more).length ≤ after.length) :
    Longest c g (src ++ 10 :: more) chunk (rest ++ 10 :: more) :=
  ⟨by rw [step.parts,List.append_assoc],step.nonempty,(goal g (safe_lf _)).mpr step.recognized,
    bound,advance_number step⟩

theorem advance (step : Longest c g src chunk rest)
    (bound : ∀ after, lexical c g.nt (src ++ 10 :: 41 :: more) after →
      (rest ++ 10 :: 41 :: more).length ≤ after.length) :
    Longest c g (src ++ 10 :: 41 :: more) chunk (rest ++ 10 :: 41 :: more) :=
  advance_lf step bound

end Ecma262.Runtime.DynamicEarlyAudit.LexBoundary
