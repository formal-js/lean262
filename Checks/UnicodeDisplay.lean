import Ecma262.RegExp.Reader.Escape.UnicodeDisplay

namespace Checks.UnicodeDisplay
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.Reader
open Ecma262.RegExp.Reader.UnicodeDisplay
set_option maxRecDepth 8192

/-- Covers any flag order with the UnicodeSets mode enabled, including
named captures and string-valued classes. No externally supplied
derivation of a lexical RegularExpressionLiteral is required. -/
theorem sets {source flags : JSString} {browser : Bool} {tree : Node} {a : Nat}
    (valid : validFlags flags = true) (v : flags.val.contains 118)
    (found : (totalParsePattern browser source flags a).val = some tree)
    (pass : visible (UTF16.stringToCodePoints source)) (b c : Nat) :
    let slots : Slots := ⟨source,flags,tree,browser⟩
    (∃ d : Parse {} .RegularExpressionLiteral []
      (input ([47] ++ UTF16.stringToCodePoints source ++ [47] ++ UTF16.stringToCodePoints flags)),
      isValidRegularExpressionLiteral browser (root d) ∧
      (root d).regExpLiteral = some (source,flags) ∧
      literalPattern browser (UTF16.stringToCodePoints source) (UTF16.stringToCodePoints flags)
        (some tree)) ∧
    ((Executable.compiled slots).isSome = true →
      (display slots b).map Subtype.val = some source ∧
      (display slots c (some source)).map Subtype.val = some source) := by
  have unicode : (flags.val.contains 117 || flags.val.contains 118) = true := by rw [v];simp
  refine ⟨reparses (main_of_unicode unicode) valid (UnicodeDisplay.read found) pass,?_⟩
  intro compiled
  have fresh := (reader valid unicode found b none).mpr ⟨compiled,pass,.inl rfl⟩
  exact ⟨fresh,display_reuse fresh⟩

/-- With an odd run of backslashes the slash is part of an escape.
With an even run of backslashes it remains a delimiter. -/
theorem parity (n : Nat) :
    visible (List.replicate (2*n) 92 ++ [47]) = false ∧
    visible (List.replicate (2*n+1) 92 ++ [47]) = true := by
  have even : ∀ s, s = State.first ∨ s = .outside →
      good s (((List.replicate (2*n) (92 : CodePoint)) ++ [47]).map Fin.val) = false ∧
      good s (((List.replicate (2*n+1) (92 : CodePoint)) ++ [47]).map Fin.val) = true := by
    induction n with
    | zero => rintro _ (rfl|rfl) <;> exact ⟨rfl,rfl⟩
    | succ n ih =>
      rintro s (rfl|rfl) <;> rw [Nat.mul_succ] <;>
        simp only [List.replicate_succ,List.cons_append,List.map_cons] <;>
        exact ih .outside (.inr rfl)
  obtain ⟨no,yes⟩ := even .first (.inl rfl)
  rw [visible,visible,no,yes]
  simp

-- Nested /v syntax uses a flat lexical class. The first unescaped ']'
-- closes it, so a later slash can require escaping again.
example : printableBody [91,91,47,93,93] = true := rfl
example : printableBody [91,91,93,47,93] = false := rfl
example : printableBody [91,91,93,92,47,93] = true := rfl
example : printableBody [91,92,93,47,93] = true := rfl
example : printableBody [91,92,8232,93] = false := rfl
example : printableBody [92,13] = false := rfl
example : printableBody [92,42,92,47] = true := rfl
example : printableBody [42,97] = false := rfl
example : printableBody [0xd800,0x1f600,0xdfff] = true := rfl
example : printableBody [] = false := rfl

private def units (s : String) : Units :=
  s.toList.flatMap (fun c => UTF16.encode ⟨c.val.toNat,c.valid.elim (by omega) (by omega)⟩)

private def lit (s : String) (h : (units s).length < 2^53 := by decide) : JSString := ⟨units s,h⟩

private def fresh (source flags : JSString) (browser : Bool := false) : Bool := Id.run do
  let some tree := (totalParsePattern browser source flags).val | return false
  let slots : Slots := ⟨source,flags,tree,browser⟩
  return (display slots).map Subtype.val == some source

#guard fresh (lit "[[a]--[b]]") (lit "v")
#guard fresh (lit "[\\q{ab|cd}]") (lit "vi") true
#guard fresh (lit "(?<x>a)\\k<x>") (lit "du") true
#guard fresh (lit "(?<=a|b)\\/+") (lit "u")
#guard fresh (lit "[/]") (lit "u")
#guard fresh ⟨[0xd800,0xd83d,0xde00,0xdfff],by decide⟩ (lit "v")
#guard !fresh (lit "a/b") (lit "u")
#guard !fresh (lit "a\nb") (lit "v")

end Checks.UnicodeDisplay
