import Ecma262.RegExp.Reader.Escape.Mixed.Bridge
import Ecma262.RegExp.Reader.Escape.Mixed.Alternating

namespace Checks.EscapeMixed
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.Reader
open Ecma262.RegExp.Reader.Respell
open Ecma262.RegExp.Reader.Respell.Mixed

/-- The executable reader and executable display operation, for arbitrary
budgets, agree with the derived lexical and full matching semantics. -/
theorem displayed {s flags : JSString} {annex : Bool} (h : Flags annex flags)
    (ok : Admits s.val) (nonempty : s.val ≠ []) (size : (s.val.flatMap emit).length < 2^53)
    (readBudget displayBudget : Nat) :
    ∃ tree, (totalParsePattern annex s flags readBudget).val = some tree ∧
      let slots : Slots := ⟨s,flags,tree,annex⟩
      let out := escaped s size
      (displayPattern slots displayBudget).map Subtype.val = some out ∧
      ∃ d : Parse {} .RegularExpressionLiteral []
          (input ([47] ++ UTF16.stringToCodePoints out ++ [47] ++ UTF16.stringToCodePoints flags)),
        isValidRegularExpressionLiteral annex (root d) ∧
        (root d).regExpLiteral = some (out,flags) ∧
        ∃ candidate, literalPattern annex (UTF16.stringToCodePoints out)
            (UTF16.stringToCodePoints flags) (some candidate) ∧
          captureNames candidate = captureNames tree ∧
          ∀ inputString i, matchAt slots inputString i =
            matchAt {slots with source := out,pattern := candidate} inputString i := by
  obtain ⟨tree,eq,valid⟩ := reader h ok readBudget
  exact ⟨tree,eq,chosen h ok valid.parsed nonempty size displayBudget,
    displayed_literal (certified h ok valid.parsed nonempty size)⟩

theorem length_threshold (readBudget displayBudget : Nat) :
    ∃ s tree, Admits s.val ∧ Nonuniform s.val ∧ s.val.length = 1501199875790166 ∧
      (totalParsePattern false s JSString.empty readBudget).val = some tree ∧
      Ready ⟨s,JSString.empty,tree,false⟩ ∧
      (displayPattern ⟨s,JSString.empty,tree,false⟩ displayBudget).isSome = false :=
  sharp (flags := JSString.empty) (annex := false) ⟨rfl,by decide,rfl⟩ readBudget displayBudget

/-- U+2028 and U+2029 are followed by further hexadecimal digits,
and the input also mixes a supplementary character with both kinds of
isolated surrogates on either side of the slash. -/
private def source : JSString :=
  ⟨[94,0xd800,47,0xdc00,8232,48,8233,70,46,13,10,0xd834,0xdd1e,36],by decide⟩

private def expected : JSString :=
  ⟨[94,0xd800,92,47,0xdc00,92,117,50,48,50,56,48,92,117,50,48,50,57,70,
    46,92,114,92,110,0xd834,0xdd1e,36],by decide⟩

private def run (annex : Bool) (flags : JSString) : Option JSString := do
  let tree ← (totalParsePattern annex source flags).val
  let out ← displayPattern ⟨source,flags,tree,annex⟩ 0
  return out.val

#guard run false JSString.empty == some expected
#guard run false ⟨[117,105],by decide⟩ == some expected
#guard run true ⟨[118,109],by decide⟩ == some expected


theorem threshold_answer (readBudget displayBudget : Nat) :
    ∃ slots out, slots.source.val.length = 1501199875790166 ∧
      (totalParsePattern false slots.source JSString.empty readBudget).val = some slots.pattern ∧
      Ready slots ∧ (displayPattern slots displayBudget).isSome = false ∧
      (displayOrCompact slots displayBudget).map Subtype.val = some out ∧ out.val.length ≤ 30 :=
  Compact.sharp_answer readBudget displayBudget

/-- Alternation here means a string of alternating U+2028 and U+2029
code units, with no regexp disjunction. Adjacent equal runs cannot
shorten this family. This records a remaining policy limit only. -/
theorem alternating_miss (readBudget displayBudget : Nat) :
    ∃ slots, Ready slots ∧ slots.source.val.length = 1501199875790166 ∧
      (totalParsePattern false slots.source JSString.empty readBudget).val = some slots.pattern ∧
      (displayOrCompact slots displayBudget).isSome = false := by
  suffices step : ∀ n, 2*n = 1501199875790166 →
      ∃ slots, Ready slots ∧ slots.source.val.length = 1501199875790166 ∧
        (totalParsePattern false slots.source JSString.empty readBudget).val = some slots.pattern ∧
        (displayOrCompact slots displayBudget).isSome = false from step 750599937895083 (by decide)
  intro n eq
  obtain ⟨tree,read,valid,test⟩ := Alternating.answer n (by omega) readBudget displayBudget
  exact ⟨_,valid,(Alternating.length n).trans eq,read,Bool.eq_false_iff.mpr
    (fun hit => (show ¬12*n < 2^53 by omega) (test.mp hit))⟩

private def units (s : String) : Units :=
  s.toList.flatMap (fun c => UTF16.encode ⟨c.val.toNat,c.valid.elim (by omega) (by omega)⟩)

private def lit (s : String) (h : (units s).length < 2^53 := by decide) : JSString := ⟨units s,h⟩

private def fallback (s : JSString) (flags : JSString := JSString.empty)
    (annex : Bool := false) : Option JSString := do
  let tree ← (totalParsePattern annex s flags).val
  let out ← Segments.fallback ⟨s,flags,tree,annex⟩ 0 none
  return out.val

private def reuse (s cached : JSString) (flags : JSString := JSString.empty)
    (annex : Bool := false) : Option JSString := do
  let tree ← (totalParsePattern annex s flags).val
  let out ← displayOrCompact ⟨s,flags,tree,annex⟩ 0 (some cached)
  return out.val

-- Fresh run encoding, including escaped line separators, flags that
-- change literal matching, and code points spanning two UTF-16 units.
#guard fallback ⟨[8232,8233,8233,8233],by decide⟩ == some (lit "\\u2028\\u2029{3}")
#guard fallback (lit "///aaa\n\n") (lit "i") == some (lit "\\/{3}a{3}\\n{2}")
#guard fallback (lit "a{3}aa//") (lit "u") == some (lit "a{5}\\/{2}")
#guard fallback (lit "😀😀😀//") (lit "v") true == some (lit "😀{3}\\/{2}")
#guard fallback (lit "x////x") JSString.empty true == some (lit "x\\/{4}x")
#guard fallback (lit "\\.\\.//") == some (lit "\\u002e{2}\\/{2}")
#guard fallback (lit "x{9999999999999999999999999}xx") ==
  some (lit "x{10000000000000000000000001}")

-- Recheck the complete cached program, including count, order and
-- capture effects. Bounded ranges and look-alike wildcard atoms fail.
#guard reuse (lit "aa///") (lit "a{2}\\/{3}") == some (lit "a{2}\\/{3}")
#guard reuse (lit "aa///") (lit "a{2}\\/{3}?") == some (lit "a{2}\\/{3}?")
#guard reuse (lit "aa///") (lit "a{2}\\/{2}") == none
#guard reuse (lit "aa///") (lit "a{2}\\/{2,3}") == none
#guard reuse (lit "aa///") (lit "\\/{3}a{2}") == none
#guard reuse (lit "aa///") (lit "(a{2})\\/{3}") == none
#guard reuse (lit "aa///") (lit ".{2}\\/{3}") == none
#guard reuse (lit "aa///") (lit "a{2}///") == none

end Checks.EscapeMixed
