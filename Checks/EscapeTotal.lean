import Ecma262.RegExp.Reader.Escape.Compact

namespace Checks.EscapeTotal
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.Reader
open Ecma262.RegExp.Reader.Respell

/-- A newly produced display is a stable choice at every later budget.
The prior is checked against the actual pattern, not returned on trust. -/
theorem reuse (slots : Slots) (fuel next : Nat)
    {s : JSString} (found : (displayPattern slots fuel).map Subtype.val = some s) :
    (displayPattern slots next (some s)).map Subtype.val = some s := by
  have aligned : CanDisplay slots s ∧ Ready slots := by
    unfold displayPattern at found
    split at found
    · rename_i out h _
      have same : out = s := Option.some.inj found
      exact ⟨same ▸ h.2.2,h.2.1⟩
    · contradiction
  have yes := (displayPattern_iff slots next (some s)).mpr
    ⟨aligned.2,s,.head _,aligned.1⟩
  obtain ⟨result,h⟩ := Option.isSome_iff_exists.mp yes
  have get : (displayPattern slots next (some s)).map Subtype.val = some result.val := by rw [h]; rfl
  exact get.trans (congrArg some (displayPattern_stable slots next s get))

theorem directly_printable (slots : Slots) (fuel : Nat)
    (ok : Ready slots) (p : CodePoint) (xs : Source)
    (src : UTF16.stringToCodePoints slots.source = p :: xs)
    (first : p.val ≠ 42)
    (safe : ∀ q ∈ p :: xs, q.val ∉ [10,13,8232,8233,92,47,91]) :
    (displayPattern slots fuel).isSome = true :=
  (displayPattern_body slots fuel (src.symm ▸ Printable.ordinary p xs first safe)).mpr ok

theorem empty (slots : Slots) (ok : Ready slots) (src : slots.source = JSString.empty)
    (fuel : Nat) : (displayPattern slots fuel).isSome = true :=
  (displayPattern_empty slots fuel src).mpr ok

/-- Both pointwise proposals fail at this length. -/
theorem expansion_ceiling :
    ∃ slots, Ready slots ∧ slots.source.val.length = 2^52 ∧
      ¬∃ s ∈ pointwise slots.source, CanDisplay slots s := by
  let n := 2^52
  have small : n < 2^53 := by decide
  refine ⟨Slashes.originalSlots n small,Slashes.available n small,Slashes.unit_length false n,?_⟩
  exact fun found => (show ¬2*n < 2^53 by decide)
    ((Slashes.pointwise_coverage n small).mp found)

/-- The executable fallback removes the length obstruction on this
entire family. The proof uses the full parser, the quantified matcher
and its continuation semantics without constructing an enormous list. -/
theorem ceiling_answer (fuel : Nat) :
    ∃ slots out, Ready slots ∧ slots.source.val.length = 2^52 ∧
      (displayPattern slots fuel).map Subtype.val = some out ∧ out.val.length ≤ 20 := by
  let n := 2^52
  have small : n < 2^53 := by decide
  exact ⟨Slashes.originalSlots n small,Slashes.compact n small,Slashes.available n small,
    Slashes.unit_length false n,Slashes.above_ceiling n small (by decide) fuel⟩

private def units (s : String) : Units :=
  s.toList.flatMap (fun c => UTF16.encode ⟨c.val.toNat,c.valid.elim (by omega) (by omega)⟩)

private def lit (s : String) (h : (units s).length < 2^53 := by decide) : JSString := ⟨units s,h⟩

private def exampleSlots (source : JSString) (flags : JSString) (annex : Bool) : Option Slots := do
  let tree ← (totalParsePattern annex source flags).val
  return ⟨source,flags,tree,annex⟩

private def display (source : JSString) (flags : JSString := JSString.empty)
    (annex : Bool := false) (prior : Option JSString := none) : Option JSString := do
  let slots ← exampleSlots source flags annex
  return (← displayPattern slots 0 prior).val

-- The old budgeted reader cannot certify even this simplest example.
#guard (exampleSlots (lit "a") JSString.empty false).any fun slots =>
  (Reader.escapePattern slots 0).isNone && (displayPattern slots 0).isSome
#guard display (lit "/") == some (lit "\\/")
#guard display (lit "") (lit "gimsuy") == some (lit "(?:)")
#guard display (lit "") (lit "v") true == some (lit "(?:)")
#guard display (lit "") JSString.empty true == some (lit "(?:)")
#guard display (lit "[/]/") == some (lit "[/]\\/")
#guard display (lit "(?<x>/)\\k<x>") (lit "u") == some (lit "(?<x>\\/)\\k<x>")
#guard display (lit "(?<=\n)/") == some (lit "(?<=\\n)\\/")
#guard display (lit "[\\q{\n|a}]") (lit "v") == some (lit "[\\q{\\n|a}]")
#guard display (lit "[[\n]--[\r]]") (lit "v") == some (lit "[[\\n]--[\\r]]")
#guard display ⟨[0xd800,47,0xdc00,8233],by decide⟩ (lit "u") ==
  some ⟨[0xd800,92,47,0xdc00,92,117,50,48,50,57],by decide⟩

-- Annex B's lone reverse solidus, class-bound range, modifier conflict,
-- and omitted NamedCaptureGroups parameter.
#guard display (lit "\\c/") JSString.empty true == some (lit "\\c\\/")
#guard display (lit "[\\d-\n]") JSString.empty true == some (lit "[\\d-\\n]")
#guard display (lit "(?i-i:/)") JSString.empty true == some (lit "(?i-i:\\/)")
#guard display (lit "(?<x>)+[\\k]+/") JSString.empty true == some (lit "(?<x>)+[\\k]+\\/")

-- An arbitrary cached spelling must itself satisfy the lexical,
-- priority, and semantic checks. Neither invalid flags nor a stale
-- spelling for another matcher is a witness.
#guard display (lit "/") JSString.empty false (some (lit "\\u002F")) == some (lit "\\u002F")
#guard display (lit "/") JSString.empty false (some (lit "/")) == none
#guard display (lit "/") JSString.empty false (some (lit "b")) == none
#guard display (lit "/") (lit "gg") == none
#guard display (lit "/") (lit "uv") == none
#guard (exampleSlots (lit "a") JSString.empty false).any fun slots =>
  (displayPattern {slots with source := lit "b"} 0).isNone

-- A cached compressed spelling takes the same route as a fresh
-- fallback, including the quantifier's grammar and capture checks.
#guard display (lit "///") JSString.empty false (some (lit "\\/{3}")) == some (lit "\\/{3}")
#guard display (lit "///") (lit "v") true (some (lit "\\/{3}")) == some (lit "\\/{3}")
#guard display (lit "\n\n") (lit "u") false (some (lit "\\n{2}")) == some (lit "\\n{2}")
#guard display (lit "\r\r") JSString.empty true (some (lit "\\r{2}")) == some (lit "\\r{2}")
#guard display (lit "AAA") (lit "iu") false (some (lit "A{3}")) == some (lit "A{3}")
#guard display ⟨[0xd800,0xd800],by decide⟩ (lit "u") false (some (lit "\\uD800{2}")) ==
  some (lit "\\uD800{2}")
#guard display (lit "///") JSString.empty false (some (lit "\\/{2}")) == none
#guard display (lit "///") JSString.empty false (some (lit "\\/{2,3}")) == none
#guard display (lit "///") JSString.empty false (some (lit "(\\/){3}")) == none
#guard display (lit "...") JSString.empty false (some (lit "\\.{3}")) == none
#guard display ⟨[0xd800,0xdc00],by decide⟩ (lit "u") false (some (lit "\\uD800{2}")) == none

end Checks.EscapeTotal
