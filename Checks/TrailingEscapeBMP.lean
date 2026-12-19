import Ecma262.RegExp.Reader.Escape.TrailingEscape

namespace Checks.TrailingEscapeBMP
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.Reader
open Ecma262.RegExp.Reader.Respell
open Ecma262.RegExp.Reader.Trailing
open Ecma262.RegExp.Reader.Respell.AnnexMixed (Flags bmp)

/-- The literal and matcher bridge includes arbitrary positions and
input strings, not just the console representation of the pattern. -/
theorem matcher (u : Unit16) (legal : Leading.Admissible u) (a b : Nat) :
    ∃ tree, (totalParsePattern true (source u) JSString.empty a).val = some tree ∧
      let slots := bmp (source u) JSString.empty tree
      (display slots b).map Subtype.val = some (source u) ∧
      ∃ candidate, literalPattern true (UTF16.stringToCodePoints (source u)) [] (some candidate) ∧
        captureNames candidate = captureNames tree ∧
        ∀ s i, matchAt slots s i = matchAt {slots with pattern := candidate} s i := by
  obtain ⟨_,_,_,tree,parsed,_,chosen⟩ := trailingEscapeBMP u legal a b
  refine ⟨tree,parsed,chosen,?_⟩
  cases eq : display (bmp (source u) JSString.empty tree) b with
  | none => rw [eq] at chosen;contradiction
  | some answer =>
    rw [eq] at chosen
    have proof := answer.property
    rw [Option.some.inj chosen] at proof
    obtain ⟨_,_,_,candidate,pass,names,same⟩ := displayed_literal proof
    exact ⟨candidate,pass,names,same⟩

/-- A supplementary character, an unpaired trail and a high surrogate
at the boundary. In BMP matching mode these are four independent units,
while the lexical grammar receives three code points for the prefix. -/
def mixed (u : Unit16) : JSString :=
  ⟨[0xd83d,0xde42,0xdc00,0xd800,92,u],show 6 < 2^53 by decide⟩

theorem mixedText (u : Unit16) :
    UTF16.stringToCodePoints (mixed u) = [0x1f642,0xdc00,0xd800,92,UTF16.single u] := by
  rw [points (s := mixed u) (xs := [0xd83d,0xde42,0xdc00,0xd800]) (u := u) rfl]
  rfl

theorem mixedDisplay (u : Unit16) (f : JSString) (flags : Flags f) (a b : Nat) :
    ∃ tree, (totalParsePattern true (mixed u) f a).val = some tree ∧
      Ready (bmp (mixed u) f tree) ∧
      ∀ prior, ((display (bmp (mixed u) f tree) b prior).map Subtype.val = some (mixed u) ↔
        Leading.Admissible u ∧ (prior = none ∨ prior = some (mixed u))) := by
  refine selected (xs := [0xd83d,0xde42,0xdc00,0xd800]) (u := u) rfl ?_ ?_ flags a b
  · intro p mem
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> unfold Plain <;> decide
  · intro x mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> decide

/-- Escaped pipe, quantifier prefixes, escaped delimiter, a pair of
backslashes, the legacy lone c, and isolated surrogate boundaries. -/
theorem special (u : Unit16) (mem : u.val ∈ [124,42,43,63,123,47,92,99,0xd800,0xdfff]) (budget : Nat) :
    ∃ tree, (totalParsePattern true (source u) JSString.empty budget).val = some tree ∧
      (display (bmp (source u) JSString.empty tree) budget).map Subtype.val = some (source u) := by
  have ok : Leading.Admissible u := by simp [Leading.Admissible] at mem ⊢;omega
  obtain ⟨_,_,_,tree,eq,_,shown⟩ := trailingEscapeBMP u ok budget budget
  exact ⟨tree,eq,shown⟩

theorem line (u : Unit16) (bad : u.val ∈ [10,13,8232,8233]) (f : JSString) :
    ¬Escape.literal (source u) f :=
  fun lex => admissible (xs := [97]) (u := u) rfl lex bad

end Checks.TrailingEscapeBMP
