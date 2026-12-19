module

public import Ecma262.Runtime.DynamicEarlyAuditLexEnd

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Cuts
open Grammar TokenAudit

theorem nontrivia_lf {g : Goal} (read : lexical c g.nt (chunk ++ suffix) suffix)
    (keep : ¬trivia c (chunk ++ suffix) suffix) : chunk.getLast? ≠ some 10 :=
  LexEnd.nontrivia_lf (g := g) read keep

theorem token_noLF (scan : Scan c first pending goals src tokens) (mem : t ∈ tokens) :
    t.text ≠ [] ∧ t.text.getLast? ≠ some 10 := by
  obtain ⟨_,_,g,_,_,_,_,step,keep⟩ := scan_category scan mem
  exact ⟨step.nonempty,nontrivia_lf (g := g) step.recognized keep⟩

private theorem append_last {xs ys : Source} (ne : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  rw [List.getLast?_append]
  cases h : ys.getLast? with
  | none => exact (ne (List.getLast?_eq_none_iff.mp h)).elim
  | some => rfl

/-- The raw text of any selected substream of emitted tokens cannot
end with a line feed. No restriction on their leading trivia is needed. -/
theorem raw_noLF (scan : Scan c first pending goals src tokens)
    (subset : ∀ t ∈ part, t ∈ tokens) : (rawTokens part).getLast? ≠ some 10 := by
  cases h : part.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff.mp h]
    intro bad;contradiction
  | some t =>
    obtain ⟨xs,rfl⟩ := List.getLast?_eq_some_iff.mp h
    obtain ⟨live,good⟩ := token_noLF scan (subset t (by simp))
    simp only [rawTokens,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      ←List.append_assoc]
    rw [append_last live]
    exact good

end Ecma262.Runtime.DynamicEarlyAudit.Cuts
