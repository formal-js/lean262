module

public import Ecma262.Grammar.TemplateAudit.Predict
public import Ecma262.Grammar.ParseFailure.First

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TemplateAudit
open Runtime.SourceAgreement.Localization
open Lexical Numerals Quoted
open StringNumeric (point tokens Base)
open Template

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {c : Config} {k : NT} {ds rest : List Nat} {xs : List Node}

open ParseFailure

variable {g : Goal} {a b : Source} {tail : Bool}

def allows (g : Goal) (tail : Bool) : Bool :=
  !tail || (g == .divOrTail || g == .regexpOrTail)

def opening (tail : Bool) : CodePoint := if tail then 125 else 96
def wrapper (tail : Bool) : NT := if tail then .TemplateSubstitutionTail else .Template

def Kind.isTail : Kind → Bool
  | .single | .head => false
  | .middle | .tail => true

theorem Kind.opener (kind : Kind) : (opening kind.isTail).val = kind.first := by cases kind <;> rfl

theorem Kind.wrapper (kind : Kind) : TemplateAudit.wrapper kind.isTail = kind.goal := by
  cases kind <;> rfl

private def excluded (tail : Bool) : List NT :=
  [.WhiteSpace,.LineTerminator,.Comment,.HashbangComment,.HTMLCloseComment,
   .SingleLineHTMLOpenComment,.SingleLineHTMLCloseComment,.SingleLineDelimitedComment,
   .WhiteSpaceSequence,.SingleLineDelimitedCommentSequence,.LineTerminatorSequence,
   .MultiLineComment,.SingleLineComment,.DivPunctuator,.RegularExpressionLiteral,
   .BinaryIntegerLiteral,.DecimalBigIntegerLiteral,.DecimalDigit,.DecimalIntegerLiteral,
   .DecimalLiteral,.HexIntegerLiteral,.IdentifierName,.IdentifierStart,.IdentifierStartChar,
   .LegacyOctalIntegerLiteral,.NonDecimalIntegerLiteral,.NonOctalDecimalIntegerLiteral,
   .NonZeroDigit,.NumericLiteral,.OctalIntegerLiteral,.PrivateIdentifier,.StringLiteral,
   .UnicodeIDStart,.Punctuator,.OtherPunctuator,.OptionalChainingPunctuator] ++
  if tail then [.CommonToken,.Template,.NoSubstitutionTemplate,.TemplateHead]
  else [.RightBracePunctuator,.TemplateSubstitutionTail,.TemplateMiddle,.TemplateTail]

private theorem closed (c : Config) (tail : Bool) :
    Closed c (excluded tail) (opening tail) := by
  cases c with
  | mk annex moduleGoal strict _ _ _ =>
    cases tail <;> cases annex <;> cases moduleGoal <;> cases strict <;> rfl

private def leads (tail : Bool) (dest : NT) (r : Rule) : Bool :=
  match r.rhs with
  | [.call n []] => n == dest || (excluded tail).contains n
  | _ => false

private theorem forward (ok : (productions c k).all (leads tail target))
    (h : lexical c k (opening tail :: a) b) : lexical c target (opening tail :: a) b := by
  obtain ⟨d⟩ := h
  generalize eq : input (opening tail :: a) = ts at d
  cases d with
  | @call _ r _ _ _ _ _ _ mem _ sub _ more =>
    cases more
    have allowed := List.all_eq_true.mp ok _ mem
    unfold leads at allowed
    split at allowed <;> try contradiction
    rename_i nt row
    rw [row] at sub
    rcases Bool.or_eq_true_iff.mp allowed with same|other
    · cases beq_iff_eq.mp same
      unfold lexical
      rw [eq]
      exact ⟨sub⟩
    · exact False.elim (Closed.noStart (closed c tail) sub other
        (t := ⟨[opening tail],false,[]⟩) (tail := input a) eq.symm rfl)

theorem lexical_goal (ok : allows g tail = true) (h : lexical c g.nt (opening tail :: a) b) :
    lexical c (wrapper tail) (opening tail :: a) b := by
  cases tail with
  | false =>
    have common : lexical c .CommonToken (opening false :: a) b := by
      apply forward _ h
      cases g <;> first | rfl | skip
      cases c with
      | mk annex mod _ _ _ _ => cases annex <;> cases mod <;> rfl
    exact forward rfl common
  | true =>
    apply forward _ h
    cases g <;> first | contradiction | rfl

theorem no_number : ¬ lexical c .NumericLiteral (opening tail :: a) b :=
  Closed.noLexical (closed c tail) (by cases tail <;> decide)

theorem keep : ¬ trivia c (opening tail :: a) b := by
  rintro (h|h|h|h|h)
  all_goals exact Closed.noLexical (closed c tail) (by cases tail <;> decide) h

theorem no_tail (off : allows g true = false) (h : lexical c g.nt (125 :: a) b) :
    lexical c .RightBracePunctuator (125 :: a) b := by
  apply forward (tail := true) _ h
  cases g <;> first | contradiction | rfl | skip
  cases c with
  | mk annex mod _ _ _ _ => cases annex <;> cases mod <;> rfl

/-- The hashbang-capable initial goal admits neither a continuation
nor a bare right brace. -/
theorem no_initial_brace : ¬lexical c Goal.initial.nt (125 :: a) b := by
  intro found
  apply no_number (tail := true) (a := a) (b := b) (c := c)
  apply forward _ found
  cases c with
  | mk annex mod _ _ _ _ => cases annex <;> cases mod <;> rfl

end Ecma262.Grammar.TemplateAudit
