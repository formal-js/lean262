module

public import Ecma262.Grammar.FormatControls.Whitespace

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.FormatControls

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Closed families of lexical productions. Identifier continuation
is the only extra character class in the second family. -/
private def restricted (join : Bool) : List NT :=
  [.Punctuator,.OptionalChainingPunctuator,.OtherPunctuator,.DivPunctuator,.RightBracePunctuator,
   .ReservedWord,.NullLiteral,.BooleanLiteral,.NumericLiteral,.NumericLiteralSeparator,
   .DecimalBigIntegerLiteral,.NonDecimalIntegerLiteral,.BigIntLiteralSuffix,.DecimalLiteral,
   .DecimalIntegerLiteral,.DecimalDigits,.DecimalDigit,.NonZeroDigit,.ExponentPart,
   .ExponentIndicator,.SignedInteger,.BinaryIntegerLiteral,.BinaryDigits,.BinaryDigit,
   .OctalIntegerLiteral,.OctalDigits,.LegacyOctalIntegerLiteral,.NonOctalDecimalIntegerLiteral,
   .LegacyOctalLikeDecimalDigits,.OctalDigit,.NonOctalDigit,.HexIntegerLiteral,.HexDigits,
   .HexDigit,.Hex4Digits,.CodePoint,.UnicodeEscapeSequence,.UnicodeIDStart,
   .IdentifierStart,.IdentifierStartChar] ++
  if join then [.IdentifierName,.PrivateIdentifier,.IdentifierPart,.IdentifierPartChar,
      .UnicodeIDContinue,.RegularExpressionFlags] else []

private def permitted (join : Bool) : Atom → Bool
  | .chars ns => ns.all (fun n => decide (32 < n ∧ n < 128))
  | .char .idStart => true
  | .char .idContinue => join
  | .call nt _ => (restricted join).contains nt
  | .opt a => permitted join a
  | .look .. | .noLT => true
  | _ => false

private theorem closed (c : Config) (join : Bool) :
    (restricted join).all (fun n =>
      (productions c n).all fun r => r.rhs.all (permitted join)) = true := by
  cases join <;> rfl

variable {p : CodePoint} {join : Bool} {c : Config}

private def Outside (join : Bool) (p : CodePoint) : Prop :=
  (p.val ≤ 32 ∨ 127 < p.val) ∧ ID_Start p.val = false ∧
  (join = true → ID_Continue p.val = false)

private theorem Outside.cf (cf : IsFormat p)
    (notJoin : join = true → p.val ≠ 8204 ∧ p.val ≠ 8205) : Outside join p := by
  obtain ⟨high,_,_,_,start,part⟩ := facts cf
  exact ⟨.inr high,start,fun enabled => Bool.eq_false_iff.mpr fun hit =>
    (part.mp hit).elim (notJoin enabled).1 (notJoin enabled).2⟩

private theorem absent (outside : Outside join p)
    (d : Derivation c (productions c) env body ts rest)
    (good : body.all (permitted join) = true) :
    ∃ xs, spelling ts = xs ++ spelling rest ∧ p.val ∉ xs := by
  induction d with
  | done => exact ⟨[],rfl,by simp⟩
  | @chars text _ _ _ _ ps h _ ih =>
    obtain ⟨ascii,ok⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨xs,eq,miss⟩ := ih ok
    refine ⟨text ++ xs,?_,?_⟩
    · rw [Ecma262.Grammar.spelling_append,Ecma262.Grammar.spelling_of_input,h,eq,List.append_assoc]
    · intro mem
      rcases List.mem_append.mp mem with yes|no
      · have small : 32 < p.val ∧ p.val < 128 := of_decide_eq_true
          (List.all_eq_true.mp (show text.all (fun n => decide (32 < n ∧ n < 128)) = true from ascii) _ yes)
        have := outside.1
        omega
      · exact miss no
  | @char _ _ _ _ k q hit _ ih =>
    obtain ⟨allow,ok⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨xs,eq,miss⟩ := ih ok
    refine ⟨q.val :: xs,congrArg (q.val :: ·) eq,?_⟩
    intro mem
    rcases List.mem_cons.mp mem with same|no
    · have e : p = q := Fin.ext same
      subst q
      obtain ⟨_,start,part⟩ := outside
      cases k <;> try contradiction
      · exact Bool.noConfusion (start.symm.trans hit)
      · exact Bool.noConfusion ((part allow).symm.trans hit)
    · exact miss no
  | word | token => contradiction
  | noLT _ _ ih | look _ _ ih | skip _ ih => exact ih (Bool.and_eq_true_iff.mp good).2
  | take _ ih => exact ih good
  | call rule _ sub _ next first tail =>
    obtain ⟨member,ok⟩ := Bool.and_eq_true_iff.mp good
    have rules := List.all_eq_true.mp (closed c join) _ (List.contains_iff_mem.mp member)
    obtain ⟨xs,eq,miss⟩ := first (List.all_eq_true.mp rules _ rule)
    obtain ⟨ys,eq',miss'⟩ := tail ok
    exact ⟨xs ++ ys,by rw [eq,eq',List.append_assoc],
      fun h => (List.mem_append.mp h).elim miss miss'⟩

private theorem excluding (outside : Outside join p)
    (ntOk : n ∈ restricted join) (lex : lexical c n (chunk ++ rest) rest) : p ∉ chunk := by
  obtain ⟨d⟩ := lex
  have guard : [.call n []].all (permitted join) = true := by
    simp [permitted,ntOk]
  obtain ⟨xs,eq,no⟩ := absent outside d guard
  rw [Ecma262.Grammar.spelling_of_input,Ecma262.Grammar.spelling_of_input,List.map_append] at eq
  have same := List.append_cancel_right eq
  rw [← same] at no
  exact fun mem => no (List.mem_map_of_mem mem)

theorem never_inside (cf : IsFormat p)
    (kind : n = .Punctuator ∨ n = .DivPunctuator ∨ n = .RightBracePunctuator ∨
      n = .NumericLiteral ∨ n = .IdentifierStart ∨ n = .ReservedWord)
    (lex : lexical c n (chunk ++ rest) rest) : p ∉ chunk := by
  apply excluding (join := false) (.cf cf (by simp)) _ lex
  rcases kind with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem only_join (cf : IsFormat p)
    (kind : n = .IdentifierName ∨ n = .PrivateIdentifier ∨ n = .RegularExpressionFlags)
    (lex : lexical c n (chunk ++ rest) rest) (inside : p ∈ chunk) :
    p.val = 8204 ∨ p.val = 8205 := by
  by_cases ok : p.val = 8204 ∨ p.val = 8205
  · exact ok
  have member : n ∈ restricted true := by rcases kind with rfl|rfl|rfl <;> decide
  exact False.elim (excluding (join := true) (.cf cf (by omega)) member lex inside)

theorem white_excluded (white : White p)
    (kind : n = .IdentifierName ∨ n = .PrivateIdentifier ∨ n = .NumericLiteral ∨
      n = .Punctuator ∨ n = .DivPunctuator ∨ n = .RightBracePunctuator ∨
      n = .RegularExpressionFlags)
    (lex : lexical c n (chunk ++ rest) rest) : p ∉ chunk := by
  obtain ⟨start,part⟩ := white.no_identifier
  have := white.plain.1
  apply excluding (join := true) ⟨by omega,start,fun _ => part⟩ _ lex
  rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end Ecma262.Grammar.FormatControls
