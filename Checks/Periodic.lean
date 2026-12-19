import Ecma262.RegExp.Reader.Escape.Periodic

namespace Checks.Periodic
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.Reader
open Ecma262.RegExp.Reader.Respell.Periodic

example : period [97,98,97,98,97,98,97,98] = some 2 := by decide
example : period [97,98,97,98,97] = none := by decide
example : period [49,49,49,49] = some 1 := by decide
example : period [] = none := by decide

/-- A successful answer must pass both syntactic checks, including
when the caller supplies a cached spelling. -/
private def checked (input : JSString) (flags : JSString := JSString.empty)
    (annex : Bool := false) (old : Option JSString := none) : Option JSString := do
  let tree ← (totalParsePattern annex input flags).val
  let out ← fallback ⟨input,flags,tree,annex⟩ 0 old
  return out.val

private def ab : JSString := ⟨[97,98,97,98,97,98],by decide⟩
private def proposalAB : JSString := ⟨[40,63,58,97,98,41,123,51,125],by decide⟩

#guard checked ab == some proposalAB
#guard checked ab (old := some proposalAB) == some proposalAB
#guard checked ab (old := some ⟨[40,63,58,98,97,41,123,51,125],by decide⟩) == none
#guard checked ab (old := some ⟨[40,97,98,41,123,51,125],by decide⟩) == none
#guard checked ab (old := some ⟨[40,63,58,97,98,41,123,50,125],by decide⟩) == none
#guard checked ab (old := some ⟨[40,63,58,97,98,41,123,50,44,51,125],by decide⟩) == none
#guard checked ⟨[97,98,97,98,97],by decide⟩ == none
#guard checked (inputPairs 2 (by decide)) == some (pairOutput 2 (by decide))
#guard checked (inputPairs 2 (by decide)) ⟨[117],by decide⟩ == some (pairOutput 2 (by decide))
#guard checked (inputPairs 3 (by decide)) ⟨[118],by decide⟩ true == some (pairOutput 3 (by decide))
#guard checked (inputPairs 4 (by decide)) JSString.empty true == some (pairOutput 4 (by decide))

end Checks.Periodic

namespace Checks.Periodic
open Ecma262 Ecma262.RegExp Ecma262.RegExp.Reader
open Ecma262.RegExp.Reader.Respell.Periodic

/-- At the first overflowing pair count the uncompressed spelling
would require 9007199254740996 code units. Check the bound by proof
without materializing the source text. -/
theorem first_overflow {flags : JSString} (allowed : Respell.AnnexMixed.AllModes.Allowed flags)
    (annex : Bool) (readBudget displayBudget : Nat) :
    ∃ src tree out, src.val.length = 1501199875790166 ∧
      (totalParsePattern annex src flags readBudget).val = some tree ∧
      (display ⟨src,flags,tree,annex⟩ displayBudget).map Subtype.val = some out ∧
      EscapePattern ⟨src,flags,tree,annex⟩ out ∧ out.val.length ≤ 34 := by
  generalize number : (750599937895083 : Nat) = n
  obtain ⟨tree,out,parse,answer,valid,bound⟩ :=
    Respell.Periodic.complete allowed annex n (by omega) readBudget displayBudget
  exact ⟨_,_,_,(Respell.Mixed.Alternating.length n).trans (by omega),
    parse,answer,valid,(bound (by omega)).2⟩

end Checks.Periodic
