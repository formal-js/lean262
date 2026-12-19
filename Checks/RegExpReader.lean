import Ecma262.RegExp.Reader

namespace Checks.RegExpReader
open Ecma262 Ecma262.Grammar Ecma262.RegExp

theorem excluded (bad : ParsePattern annex src u v none) (tree : Node) :
    ¬ ParsePattern annex src u v (some tree) := fun ok => bad ⟨tree,ok⟩

theorem invalid_flags (matched : literalText literal = some (body,flags))
    (invalid : literalFlagsValid flags = false) :
    literalEarlyError annex literal :=
  ⟨body,flags,matched,.inl invalid⟩

theorem literal_sound (_matched : literalText literal = some (body,flags))
    (answer : PLift (isValidRegularExpressionLiteral annex literal) ⊕
      PLift (literalEarlyError annex literal)) :
    answer.isLeft = true ↔ isValidRegularExpressionLiteral annex literal := by
  cases answer with
  | inl yes => exact ⟨fun _ => yes.down,fun _ => rfl⟩
  | inr no =>
    exact ⟨fun bad => by contradiction,
      fun yes => False.elim (literal_disjoint annex no.down yes)⟩

theorem no_grammar_no_acceptance (none : ¬ Nonempty
    (Parse (PatternGrammar.config annex unicode named Reader.maxCaptures)
      .Pattern (PatternGrammar.arguments unicode sets named) (input src))) :
    ¬ ∃ tree, PatternGrammar.accepted annex unicode sets named src tree := by
  rintro ⟨tree,ok⟩
  obtain ⟨d,_⟩ := Reader.accepted_wide ok
  exact none ⟨d⟩

theorem malformed (c : Bool) (ts : Stream) (fuel : Nat) :
    Reader.literalValid c (.terminal ts) fuel = .error .malformedLiteral := rfl

private def points (x : String) : Source :=
  x.toList.map fun ch => ⟨ch.toNat,by
    have legal := ch.valid
    unfold UInt32.isValidChar Nat.isValidChar at legal
    change ch.val.toNat < 1114112
    omega⟩

private def read (s : String) (annex := false) (u := false) (v := false) :
    Option (Option Node) :=
  (Reader.read annex (points s) u v 200000).toOption.map Subtype.val

private def valid (s : String) (annex := false) (u := false) (v := false) : Bool :=
  (read s annex u v).any Option.isSome

private def invalid (s : String) (annex := false) (u := false) (v := false) : Bool :=
  (read s annex u v).any Option.isNone

private def literal (s : Source) (annex := false) : Option Bool := do
  let d ← (Chart.parse {} .RegularExpressionLiteral [] (input s) 200000).toOption
  let tok := Node.token .RegularExpressionLiteral ⟨s,false,[]⟩ d.forest
  return (← (Reader.literalValid annex tok 200000).toOption).isLeft

-- No syntax response can come from an exhausted grammar search.
#guard (Reader.read false [97] false false 0).toOption.isNone
#guard (Reader.read false [40] false false 0).toOption.isNone
#guard (Reader.read true [97] true true 0).toOption.any (fun a => a.val.isNone)
#guard valid ""
#guard valid "(?:a|b){2,4}?"
#guard valid "(?i:x)"
#guard valid "(?<x>a)|(?<x>b)"
#guard invalid "(?<x>a)(?<x>b)"
#guard invalid "("
#guard invalid "["
#guard invalid "*"
#guard invalid "[z-a]"
#guard invalid "a{3,2}"
#guard invalid "\\1" false true
#guard invalid "\\u{110000}" false true
#guard valid "\\uD800\\uDC00" false true

-- Actual capture count, forward reference, Annex B octal fallback,
-- named second pass, quantifiable assertions and extended class ranges.
#guard (read "\\1(a)" true).any (fun x => x.any fun tree =>
  countLeftCapturingParensWithin tree == 1 && tree.contains .DecimalEscape &&
    !tree.contains .LegacyOctalEscapeSequence)
#guard (read "\\1" true).any (fun x => x.any fun tree =>
  !tree.contains .DecimalEscape && tree.contains .LegacyOctalEscapeSequence)
#guard valid "(?<x>a)\\k<x>" true
#guard invalid "(?<x>a)\\k<y>" true
#guard valid "(?=x)?" true
#guard invalid "(?=x)?" false true
#guard valid "[\\d-a]" true
#guard invalid "[\\d-a]" false true
#guard valid "a{2}" true
#guard valid "{x}" true

-- Unicode sets, string-valued escapes and Unicode property check.
#guard valid "[a&&b]" false false true
#guard valid "[\\q{ab|cd}]" false false true
#guard valid "\\p{General_Category=Letter}" false false true
#guard invalid "[\\P{RGI_Emoji}]" false false true
#guard invalid "\\p{NoSuchProperty}" false true
#guard literal (points "/abc/ig") == some true
#guard literal (points "/abc/gg") == some false
#guard literal (points "/a/uv") == some false
#guard literal (points "/a/w") == some false
#guard literal (points "/[z-a]/") == some false
#guard literal (points "/(?<x>a)\\k<x>/") true == some true
#guard literal [47,0xd800,47,117] == some true

-- The constructor consumes UTF-16 code units unless a Unicode flag
-- is present. A literal retains original code points in Unicode mode.
private def pair : JSString := ⟨[0xd83d,0xde00],by decide⟩
private def unicodeFlag : JSString := ⟨[117],by decide⟩
private def spellingOf (f : JSString) : Option (List Nat) := do
  let answer ← (Reader.parsePattern false pair f 200000).toOption
  return (← answer.val).text

#guard spellingOf JSString.empty == some [0xd83d,0xde00]
#guard spellingOf unicodeFlag == some [0x1f600]

end Checks.RegExpReader
