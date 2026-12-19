module

public import Ecma262.Runtime.DynamicEarlyAuditLexLine
public import Ecma262.Runtime.DynamicEarlyAuditCutsTokens

@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.LexLine
open Grammar TriviaAudit

variable {c : Config} {g : Goal} {xs rest src chunk : Source}

theorem goal_lf (read : lexical c g.nt ((xs ++ [10]) ++ rest) rest) : xs = [] := by
  by_cases skip : trivia c ((xs ++ [10]) ++ rest) rest
  · exact trivia_lf skip
  · exact (Cuts.nontrivia_lf (g := g) read skip List.getLast?_concat).elim

/-- Exactly one LF, independently of lexical goal. This is a recognition
law. A longer Annex B comment starting at that LF may win maximal munch. -/
theorem goal_lf_iff (c : Config) (g : Goal) (xs rest : Source) :
    lexical c g.nt ((xs ++ [10]) ++ rest) rest ↔ xs = [] := by
  refine ⟨goal_lf (g := g), ?_⟩
  rintro rfl
  have row : ⟨[],[.call .LineTerminator []],.always⟩ ∈ productions c g.nt := by
    rcases c with ⟨_|_,_|_,_,_,_,_⟩ <;> cases g <;> exact .tail _ (.head _)
  exact Notation.alternative_iff.mpr
    ⟨_,input [10],row,rfl,rfl,line.mpr ⟨_,rfl,by decide⟩,rfl⟩

theorem longest_lf (step : Longest c g src chunk rest) (endLF : chunk.getLast? = some 10) :
    chunk = [10] ∧ trivia c src rest := by
  obtain ⟨xs,rfl⟩ := List.getLast?_eq_some_iff.mp endLF
  have hit := step.recognized
  rw [step.parts] at hit
  obtain rfl := goal_lf (g := g) hit
  exact ⟨rfl,by rw [step.parts]; exact .inr (.inl (line.mpr ⟨_,rfl,by decide⟩))⟩

end Ecma262.Runtime.DynamicEarlyAudit.LexLine
