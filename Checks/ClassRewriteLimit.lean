import Ecma262.RegExp.Reader.Escape.ClassRewriteLimit
import Checks.ClassRewrite

namespace Checks.ClassRewrite
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.Reader
open Ecma262.RegExp.Reader.Respell Ecma262.RegExp.Reader.Respell.AnnexMixed.AllModes
open Ecma262.RegExp.Reader.UnicodeRewrite

/-- The exact uniform code-unit bound for this reader in both Unicode
modes. Some longer inputs can be displayed, as in Periodic.complete. -/
theorem uniform_iff {flags : JSString} (u : Unicode flags) (yes : Allowed flags)
    (annex : Bool) (readBudget displayBudget bound : Nat) :
    (∀ (source : JSString) (tree : Node), source.val.length ≤ bound →
      (totalParsePattern annex source flags readBudget).val = some tree →
      (display ⟨source,flags,tree,annex⟩ displayBudget).isSome = true) ↔
        bound ≤ (2^53-1)/6 := by
  constructor
  · intro all
    obtain ⟨s,t,len,parsed,_,none⟩ := ClassRewrite.Boundary.sharp yes annex readBudget
    by_cases h : bound ≤ (2^53-1)/6
    · exact h
    have bad := all s t (by omega) parsed
    rw [none] at bad;contradiction
  · intro max s t len parsed
    obtain ⟨_,_,printed,_⟩ := displayable u yes.valid parsed (by omega) displayBudget 0
    cases eq : display ⟨s,flags,t,annex⟩ displayBudget <;> simp [eq] at printed ⊢

end Checks.ClassRewrite
