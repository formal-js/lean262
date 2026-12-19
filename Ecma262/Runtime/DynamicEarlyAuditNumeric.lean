module

public import Ecma262.Grammar.Lexing

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Numeric
open Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {c : Config} {nt : NT} {ρ : Env} {rhs : List Atom} {ts part suffix : Stream}
  {xs rest tail chunk : Source} {goal : Goal}

/-- The call graph for the numeric adjacency restriction. IdentifierStart
includes Unicode escapes, and CodePoint has a condition on the consumed
text, so checking only the first code point would not suffice. -/
def family : NT → Bool
  | .IdentifierStart | .IdentifierStartChar | .UnicodeIDStart
  | .UnicodeEscapeSequence | .Hex4Digits | .CodePoint
  | .NumericLiteral | .NumericLiteralSeparator | .DecimalBigIntegerLiteral
  | .NonDecimalIntegerLiteral | .BigIntLiteralSuffix | .DecimalLiteral
  | .DecimalIntegerLiteral | .DecimalDigits | .DecimalDigit | .NonZeroDigit
  | .ExponentPart | .ExponentIndicator | .SignedInteger
  | .BinaryIntegerLiteral | .BinaryDigits | .BinaryDigit
  | .OctalIntegerLiteral | .OctalDigits | .LegacyOctalIntegerLiteral
  | .NonOctalDecimalIntegerLiteral | .LegacyOctalLikeDecimalDigits
  | .OctalDigit | .NonOctalDigit | .HexIntegerLiteral | .HexDigits | .HexDigit => true
  | _ => false

private def localAtom : Atom → Bool
  | .chars _ | .char _ => true
  | .call n _ => family n
  | .opt a => localAtom a
  | _ => false

private theorem localRule {r : Rule} (inFamily : family nt = true)
    (mem : r ∈ productions c nt) : r.rhs.all localAtom = true := by
  suffices ok : (productions c nt).all (fun row => row.rhs.all localAtom) = true from
    List.all_eq_true.mp ok r mem
  cases nt <;> first | contradiction | rfl

/-- Only the consumed prefix matters, not the following stream. Preserve
the same alternative, inherited parameters, character checks and numeric
bounds in all recursive calls. -/
private theorem changeSuffix (d : Derivation c (productions c) ρ rhs ts suffix)
    (valid : rhs.all localAtom = true) (cut : ts = part ++ suffix) (next : Stream) :
    Derives c ρ rhs (part ++ next) next := by
  induction d generalizing part next with
  | done =>
    have empty := List.append_cancel_right (cut.symm.trans (List.nil_append _).symm)
    subst part
    exact ⟨.done⟩
  | @chars text env more ts rest ps test cont ih =>
    obtain ⟨portion,matched⟩ := cont.suffix
    have eq : part = input ps ++ portion := List.append_cancel_right
      (cut.symm.trans (by rw [matched,List.append_assoc]))
    subst part
    obtain ⟨d⟩ := ih (Bool.and_eq_true_iff.mp valid).2 matched next
    rw [List.append_assoc]
    exact ⟨.chars test d⟩
  | @char env more ts rest k p test cont ih =>
    obtain ⟨portion,matched⟩ := cont.suffix
    have eq : part = ⟨[p],false,[]⟩ :: portion :=
      List.append_cancel_right (cut.symm.trans (congrArg (_ :: ·) matched))
    subst part
    obtain ⟨d⟩ := ih (Bool.and_eq_true_iff.mp valid).2 matched next
    exact ⟨.char test d⟩
  | noLT | look | word | token => contradiction
  | skip _ ih =>
    obtain ⟨d⟩ := ih (Bool.and_eq_true_iff.mp valid).2 cut next
    exact ⟨.skip d⟩
  | take _ ih =>
    obtain ⟨d⟩ := ih valid cut next
    exact ⟨.take d⟩
  | @call callee row env args consumed left more rest mem guard sub check cont inner ih =>
    obtain ⟨portion,matched⟩ := cont.suffix
    have eq : part = consumed ++ portion := List.append_cancel_right
      (cut.symm.trans (by rw [matched,List.append_assoc]))
    subst part
    obtain ⟨inFamily,remaining⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨d⟩ := ih remaining matched next
    obtain ⟨s⟩ := inner (localRule inFamily mem) rfl (portion ++ next)
    rw [List.append_assoc]
    exact ⟨.call mem guard s check d⟩


/-- Cancellation holds for arbitrary tails, with both endpoints moved
together. It does not assert that appending a suffix preserves maximality. -/
theorem cancel (localSyntax : family nt = true) :
    lexical c nt (xs ++ tail) (rest ++ tail) ↔ lexical c nt xs rest := by
  have input_tail (a : Source) : input (a ++ tail) = input a ++ input tail := List.map_append
  unfold lexical
  rw [input_tail,input_tail]
  constructor
  · rintro ⟨d⟩
    obtain ⟨portion,cut⟩ := d.suffix
    have eq : input xs = portion ++ input rest :=
      List.append_cancel_right (cut.trans (List.append_assoc ..).symm)
    rw [eq]
    exact changeSuffix d (by simp [localAtom,localSyntax]) cut _
  · rintro ⟨d⟩
    obtain ⟨portion,cut⟩ := d.suffix
    rw [cut,List.append_assoc]
    exact changeSuffix d (by simp [localAtom,localSyntax]) cut _

theorem identifierStart :
    lexical c .IdentifierStart (xs ++ tail) (rest ++ tail) ↔ lexical c .IdentifierStart xs rest :=
  cancel rfl

theorem decimalDigit :
    lexical c .DecimalDigit (xs ++ tail) (rest ++ tail) ↔ lexical c .DecimalDigit xs rest :=
  cancel rfl

theorem numericLiteral :
    lexical c .NumericLiteral (xs ++ tail) (rest ++ tail) ↔ lexical c .NumericLiteral xs rest :=
  cancel rfl

/-- The numeric restriction of a surrounding longest token remains true
on the detached segment, including when the delimiter immediately follows
a numeric literal. -/
theorem afterNumber (step : Longest c goal (xs ++ tail) chunk (rest ++ tail))
    (number : lexical c .NumericLiteral xs rest) (endPos : Source) :
    ¬lexical c .IdentifierStart rest endPos ∧ ¬lexical c .DecimalDigit rest endPos := by
  obtain ⟨noStart,noDigit⟩ := step.afterNumber (numericLiteral.mpr number) (endPos ++ tail)
  exact ⟨mt identifierStart.mpr noStart,mt decimalDigit.mpr noDigit⟩

end Ecma262.Runtime.DynamicEarlyAudit.Numeric
