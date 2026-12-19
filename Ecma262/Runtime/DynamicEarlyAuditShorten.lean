module

public import Ecma262.Runtime.DynamicEarlyAuditLexBoundary
public import Ecma262.Runtime.DynamicEarlyAuditNumeric
public import Ecma262.Runtime.DynamicEarlyAuditContext

@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.LexBoundary
open Grammar ASI

/-- Removing a suffix preserves maximality if the chosen input element
has ended. Every longer contender in the shorter source would also have
been a contender in the surrounding lexical goal. -/
theorem shorten (safe : Safe tail)
    (step : Longest c g (src ++ tail) chunk (rest ++ tail)) :
    Longest c g src chunk rest := by
  refine ⟨List.append_cancel_right (step.parts.trans (List.append_assoc ..).symm),
    step.nonempty,(goal g safe).mp step.recognized,?_,Numeric.afterNumber step⟩
  intro other contender
  have le := step.maximal _ ((goal g safe).mpr contender)
  simp only [List.length_append] at le
  omega

/-- The old lexical goal at an insertion may choose a different input
element. This condition only asks that its endpoint stays in the fragment. -/
def Contained (c : Config) (src tail : Source) : Prop :=
  ∀ {g chunk after}, Longest c g (src ++ tail) chunk after → ∃ rest, after = rest ++ tail

theorem probe (safe : Safe tail) (contained : Contained c src tail)
    (h : lookaheadAtInsertion c nt args before false pending (src ++ tail) chunk) :
    lookaheadAtInsertion c nt args before false pending src chunk := by
  obtain ⟨_,_,_,_,ctx,step,keep,ok⟩ := h
  obtain ⟨_,rfl⟩ := contained step
  exact ⟨_,_,_,_,ctx,shorten safe step,mt (trivia_iff safe).mpr keep,ok⟩

theorem contained_of_no_final
    (noEnd : ∀ g : Goal, ¬lexical c g.nt (src ++ [p]) []) : Contained c src [p] := by
  intro g chunk after step
  rcases List.append_eq_append_iff.mp step.parts with ⟨more,_,eq⟩|⟨more,_,eq⟩
  · cases more with
    | nil => exact ⟨[],eq.symm⟩
    | cons x more =>
      obtain ⟨_,zero⟩ := List.cons.inj eq
      obtain ⟨_,rfl⟩ := List.append_eq_nil_iff.mp zero.symm
      exact (noEnd g step.recognized).elim
  · exact ⟨more,eq⟩

end Ecma262.Runtime.DynamicEarlyAudit.LexBoundary
