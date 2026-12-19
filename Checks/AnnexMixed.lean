import Ecma262.RegExp.Reader.Escape.AnnexMixed.AllModes

namespace Checks.AnnexMixed
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.Reader
open Ecma262.RegExp.Reader.Respell Ecma262.RegExp.Reader.Respell.AnnexMixed

theorem pointwise {flags src : JSString} (h : AllModes.Allowed flags) (annex : Bool)
    (ok : Mixed.Admits src.val) (limit : 6 * src.val.length < 2^53)
    (readBudget displayBudget : Nat) :
    ∃ tree, (totalParsePattern annex src flags readBudget).val = some tree ∧
      (displayOrCompact ⟨src,flags,tree,annex⟩ displayBudget).isSome = true :=
  AllModes.complete h annex ok (Nat.lt_of_le_of_lt (Mixed.expansion _) limit) readBudget displayBudget

/-- Two sources of the same length in Annex B BMP mode. Both parse and
compile. Run compression gives a certified answer for one and cannot
shorten the alternating input. -/
theorem contrast {flags : JSString} (h : Flags flags) (readBudget displayBudget : Nat) :
    ∃ a b x y out,
      a.val.length = 1501199875790166 ∧ b.val.length = a.val.length ∧
      (totalParsePattern true a flags readBudget).val = some x ∧
      (totalParsePattern true b flags readBudget).val = some y ∧
      Ready (bmp a flags x) ∧ Ready (bmp b flags y) ∧
      (displayPattern (bmp a flags x) displayBudget).isSome = false ∧
      (displayOrCompact (bmp a flags x) displayBudget).map Subtype.val = some out ∧
      out.val.length ≤ 30 ∧
      (displayOrCompact (bmp b flags y) displayBudget).isSome = false := by
  generalize val : (1501199875790166 : Nat) = n
  have small : n - 2 + 2 < 2^53 := by omega
  obtain ⟨x,px,vx,_⟩ := Compact.coverage h (n-2) small readBudget displayBudget
  obtain ⟨miss,answer,bound⟩ := Compact.above h (n-2) small (by omega) vx displayBudget
  obtain ⟨y,py,vy,hit⟩ := Alternating.answer h (n/2) (by omega) readBudget displayBudget
  refine ⟨_,_,_,_,_,?_,?_,px,py,vx,vy,miss,answer,bound,Bool.eq_false_iff.mpr ?_⟩
  · exact (Mixed.separator_length _).trans (by omega)
  · exact (Mixed.Alternating.length _).trans ((show 2*(n/2) = n-2+2 by omega).trans
      (Mixed.separator_length _).symm)
  · exact fun available => (show ¬12*(n/2) < 2^53 by omega) (hit.mp available)

private def flags : JSString := ⟨[100,103,105,109,115,121],by decide⟩

example : Flags flags := ⟨by decide,by decide,by decide⟩

private def sample : JSString :=
  ⟨[94,0xd800,47,0xdc00,8232,48,8233,70,46,13,10,0xd834,0xdd1e,36],by decide⟩

private def expected : JSString :=
  ⟨[94,0xd800,92,47,0xdc00,92,117,50,48,50,56,48,92,117,50,48,50,57,70,
    46,92,114,92,110,0xd834,0xdd1e,36],by decide⟩

private def fresh (s : JSString) (prior : Option JSString := none) : Option JSString := do
  let tree ← (totalParsePattern true s flags 0).val
  let out ← displayOrCompact (bmp s flags tree) 0 prior
  return out.val

private def compact (s : JSString) : Option JSString := do
  let tree ← (totalParsePattern true s flags 0).val
  let out ← Mixed.Segments.fallback (bmp s flags tree) 0 none
  return out.val

#guard fresh sample == some expected
#guard fresh sample (some expected) == some expected
#guard fresh JSString.empty == some emptyGroup
#guard compact ⟨[8232,8233,8233,8233],by decide⟩ == some (Mixed.Compact.output 3 (by decide))
#guard fresh ⟨[8232,8233,8233,8233],by decide⟩
  (some (Mixed.Compact.output 3 (by decide))) == some (Mixed.Compact.output 3 (by decide))
#guard fresh ⟨[8232,8233,8233,8233],by decide⟩ (some (Mixed.Compact.output 2 (by decide))) == none

end Checks.AnnexMixed
