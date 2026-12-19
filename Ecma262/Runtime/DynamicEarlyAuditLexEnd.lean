module

public import Ecma262.Runtime.DynamicEarlyAuditCutsEnd
public import Ecma262.Grammar.TokenAudit.Common

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.LexEnd
open Grammar TokenAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

/-- A suffix consisting of LF followed by zero or more right braces
leaves the bit false. Thus a true bit suffices to exclude LF-'}'. -/
private def step (b : Bool) (n : Nat) : Bool :=
  if n = 10 then false else if n = 125 then b else true

/-- Nonterminals that preserve a true suffix bit. No constraint is
needed on, for example, the interior of a template literal. -/
private def stable : List NT :=
  [.IdentifierName,.PrivateIdentifier,.IdentifierStart,.IdentifierPart,.IdentifierStartChar,
   .IdentifierPartChar,.UnicodeIDStart,.UnicodeIDContinue,.UnicodeEscapeSequence,.Hex4Digits,
   .CodePoint,.HexDigits,.HexDigit,.StringLiteral,.Template,.NoSubstitutionTemplate,
   .TemplateHead,.TemplateMiddle,.TemplateTail,.TemplateSubstitutionTail,.RegularExpressionLiteral,
   .RegularExpressionFlags,.Punctuator,.OptionalChainingPunctuator,.OtherPunctuator,
   .DivPunctuator,.RightBracePunctuator,.NumericLiteral,.DecimalLiteral,.DecimalBigIntegerLiteral,
   .DecimalIntegerLiteral,.DecimalDigit,.DecimalDigits,.NonZeroDigit,.NumericLiteralSeparator,
   .NonDecimalIntegerLiteral,.BigIntLiteralSuffix,.BinaryIntegerLiteral,.OctalIntegerLiteral,
   .HexIntegerLiteral,.BinaryDigits,.BinaryDigit,.OctalDigits,.OctalDigit,.LegacyOctalIntegerLiteral,
   .NonOctalDecimalIntegerLiteral,.LegacyOctalLikeDecimalDigits,.NonOctalDigit,.ExponentPart,
   .ExponentIndicator,.SignedInteger]

/-- Lower bound for the suffix bit after processing one grammar atom.
An unexamined subgoal may return either bit. Optional atoms must account
for both the taken and the skipped alternatives. -/
private def bound (b : Bool) : Atom → Bool
  | .call n _ => b && stable.contains n
  | .chars text => text.foldl step b
  | .char k => !k.accepts 10 && !k.accepts 125
  | .look .. | .noLT => b
  | .opt a => b && bound b a
  | _ => false

private theorem checked (c : Config) :
    stable.all (fun n => (productions c n).all fun r => r.rhs.foldl bound true) = true := by
  rcases c with ⟨_|_,_|_,_,_,_,_⟩ <;> rfl

private def Lower (a b : Bool) : Prop := a = true → b = true

private theorem lower_step (h : Lower a b) (w : List Nat) :
    Lower (w.foldl step a) (w.foldl step b) := by
  induction w generalizing a b with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    unfold step
    split
    · exact id
    · split
      · exact h
      · exact id

private theorem lower_atom (h : Lower a b) (w : Atom) : Lower (bound a w) (bound b w) := by
  induction w with
  | chars => exact lower_step h _
  | call =>
    intro q
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp q
    exact Bool.and_eq_true_iff.mpr ⟨h l,r⟩
  | opt _ ih =>
    intro q
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp q
    exact Bool.and_eq_true_iff.mpr ⟨h l,ih r⟩
  | look | noLT => exact h
  | _ => exact id

private theorem lower_list (h : Lower a b) (w : List Atom) :
    Lower (w.foldl bound a) (w.foldl bound b) := by
  induction w generalizing a b with
  | nil => exact h
  | cons x xs ih => exact ih (lower_atom h x)

private theorem sound (d : Derivation c (productions c) env atoms ts rest) (h : Lower a b) :
    Lower (atoms.foldl bound a) ((spelling (d.forest.flatMap Node.span)).foldl step b) := by
  induction d generalizing a b with
  | done => exact h
  | chars eq _ ih =>
    simp only [Derivation.forest,List.flatMap_cons,Node.span,Ecma262.Grammar.spelling_append,Notation.spelling_input,eq,
      List.foldl_append,List.foldl_cons,bound]
    exact ih (lower_step h _)
  | char ok _ ih =>
    simp only [Derivation.forest,List.flatMap_cons,Node.span,Ecma262.Grammar.spelling_append,Notation.spelling_input,List.map_cons,
      List.map_nil,List.foldl_append,List.foldl_cons,List.foldl_nil,bound]
    apply ih
    intro yes
    rename_i k p _
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp yes
    have lf : p.val ≠ 10 := by
      intro eq
      obtain rfl : p = 10 := Fin.ext eq
      simp [ok] at l
    have close : p.val ≠ 125 := by
      intro eq
      obtain rfl : p = 125 := Fin.ext eq
      simp [ok] at r
    simp [step,lf,close]
  | token _ _ _ ih | word _ _ ih =>
    simp only [Derivation.forest,List.flatMap_cons,Node.span,Ecma262.Grammar.spelling_append,List.foldl_append,List.foldl_cons,bound]
    exact ih (by intro eq; contradiction)
  | noLT _ _ ih | look _ _ ih => exact ih h
  | skip _ ih =>
    apply ih
    exact fun yes => h (Bool.and_eq_true_iff.mp yes).1
  | @take _ sym body _ _ _ ih =>
    intro yes
    apply ih h
    exact lower_list (a := a && bound a sym) (b := bound a sym)
      (fun q => (Bool.and_eq_true_iff.mp q).2) body yes
  | call rule _ sub _ _ inner later =>
    simp only [Derivation.forest,List.flatMap_cons,Node.span,Ecma262.Grammar.spelling_append,List.foldl_append,List.foldl_cons,bound]
    apply later
    intro yes
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp yes
    have rows := List.all_eq_true.mp (checked c) _ (List.contains_iff_mem.mp r)
    have done := inner (a := true) (b := b) (fun _ => h l) (List.all_eq_true.mp rows _ rule)
    rwa [List.append_cancel_right sub.forest_span] at done

private theorem nontrivia {c : Config} {g : Goal} {chunk suffix : Source}
    (read : lexical c g.nt (chunk ++ suffix) suffix) (keep : ¬trivia c (chunk ++ suffix) suffix) :
    (chunk.map Fin.val).foldl step true = true := by
  obtain ⟨n,mem,⟨d⟩⟩ := (token_iff keep).mp read
  have ok : (common ++ extra g).all stable.contains = true := by cases g <;> rfl
  have yes := sound d (a := true) (b := true) id (List.all_eq_true.mp ok n mem)
  have eq : d.forest.flatMap Node.span = input chunk :=
    List.append_cancel_right (d.forest_span.trans List.map_append)
  rwa [eq,Notation.spelling_input] at yes

/-- A token can contain line breaks, but it cannot end on LF. -/
theorem nontrivia_lf {c : Config} {g : Goal} {chunk suffix : Source}
    (read : lexical c g.nt (chunk ++ suffix) suffix) (keep : ¬trivia c (chunk ++ suffix) suffix) :
    chunk.getLast? ≠ some 10 := by
  intro lf
  obtain ⟨pre,rfl⟩ := List.getLast?_eq_some_iff.mp lf
  have yes := nontrivia (g := g) read keep
  rw [List.map_append,List.foldl_append] at yes
  contradiction

/-- An input element cannot swallow the mandatory LF and final right
brace of CreateDynamicFunction in one match, even on a speculative ASI
path that uses a different lexical goal. -/
theorem no_final (c : Config) (g : Goal) (xs : Source) :
    ¬ lexical c g.nt (xs ++ [10,125]) [] := by
  intro hit
  have keep : ¬trivia c (xs ++ [10,125]) [] :=
    Cuts.no_final_trivia (front := []) (base := xs) rfl (by simp)
  have yes := nontrivia (g := g) (chunk := xs ++ [10,125]) (suffix := [])
    (by simpa using hit) (by simpa using keep)
  rw [List.map_append,List.foldl_append] at yes
  contradiction

end Ecma262.Runtime.DynamicEarlyAudit.LexEnd
