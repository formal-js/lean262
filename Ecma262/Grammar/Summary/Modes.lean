module

public import Ecma262.Grammar.Summary.Index

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Summary

set_option maxHeartbeats 5000000
set_option maxRecDepth 16384

/-- Main-body grammar used by Function.prototype.toString, and the
three distinct conditions for selecting the optional Annex B grammar. -/
inductive Scope where
  | ordinary | native | comments | patterns | statements
  deriving DecidableEq

def Scope.active (c : Config) : Scope → Bool
  | .ordinary => false
  | .native => true
  | .comments => c.annexB && !c.moduleGoal
  | .patterns => c.annexB && !c.unicodePattern
  | .statements => c.annexB && !c.strict

/-- A replacement is a complete ordered production list. Only the two
statement extensions append alternatives to the original list. -/
structure Change where
  scope : Scope
  replacement : List Rule

def change : NT → Change
  | .NativeFunction => ⟨.native,rulesNativeFunction⟩
  | .NativeFunctionAccessor => ⟨.native,rulesNativeFunctionAccessor⟩
  | .InputElementHashbangOrRegExp => ⟨.comments,rulesInputElementHashbangOrRegExp_B⟩
  | .Comment => ⟨.comments,rulesComment_B⟩
  | .MultiLineComment => ⟨.comments,rulesMultiLineComment_B⟩
  | .FirstCommentLine => ⟨.comments,rulesFirstCommentLine⟩
  | .SingleLineHTMLOpenComment => ⟨.comments,rulesSingleLineHTMLOpenComment⟩
  | .SingleLineHTMLCloseComment => ⟨.comments,rulesSingleLineHTMLCloseComment⟩
  | .SingleLineDelimitedComment => ⟨.comments,rulesSingleLineDelimitedComment⟩
  | .HTMLCloseComment => ⟨.comments,rulesHTMLCloseComment⟩
  | .SingleLineDelimitedCommentChars => ⟨.comments,rulesSingleLineDelimitedCommentChars⟩
  | .SingleLineNotAsteriskChar => ⟨.comments,rulesSingleLineNotAsteriskChar⟩
  | .SingleLinePostAsteriskCommentChars => ⟨.comments,rulesSingleLinePostAsteriskCommentChars⟩
  | .SingleLineNotForwardSlashOrAsteriskChar => ⟨.comments,rulesSingleLineNotForwardSlashOrAsteriskChar⟩
  | .WhiteSpaceSequence => ⟨.comments,rulesWhiteSpaceSequence⟩
  | .SingleLineDelimitedCommentSequence => ⟨.comments,rulesSingleLineDelimitedCommentSequence⟩
  | .Term => ⟨.patterns,rulesTerm_B⟩
  | .Assertion => ⟨.patterns,rulesAssertion_B⟩
  | .AtomEscape => ⟨.patterns,rulesAtomEscape_B⟩
  | .CharacterEscape => ⟨.patterns,rulesCharacterEscape_B⟩
  | .IdentityEscape => ⟨.patterns,rulesIdentityEscape_B⟩
  | .ClassAtomNoDash => ⟨.patterns,rulesClassAtomNoDash_B⟩
  | .ClassEscape => ⟨.patterns,rulesClassEscape_B⟩
  | .QuantifiableAssertion => ⟨.patterns,rulesQuantifiableAssertion⟩
  | .ExtendedAtom => ⟨.patterns,rulesExtendedAtom⟩
  | .InvalidBracedQuantifier => ⟨.patterns,rulesInvalidBracedQuantifier⟩
  | .ExtendedPatternCharacter => ⟨.patterns,rulesExtendedPatternCharacter⟩
  | .SourceCharacterIdentityEscape => ⟨.patterns,rulesSourceCharacterIdentityEscape⟩
  | .ClassControlLetter => ⟨.patterns,rulesClassControlLetter⟩
  | .IfStatement => ⟨.statements,rows .IfStatement ++ rulesIfStatement_B⟩
  | .ForInOfStatement => ⟨.statements,rows .ForInOfStatement ++ rulesForInOfStatement_B⟩
  | _ => ⟨.ordinary,[]⟩

/-- Exhaustive agreement of the generated alternatives, including the
ordering used for the regular expression grammar. -/
theorem overlay (c : Config) (n : NT) : productions c n =
    if (change n).scope.active c then (change n).replacement else rows n := by
  cases n <;> first | rfl | skip
  all_goals
    cases c with
    | mk annex goal strict unicode _ _ =>
      cases annex <;> cases strict <;> rfl

private theorem genuine (n : NT) (active : (change n).scope ≠ .ordinary) :
    (change n).replacement ≠ rows n := by
  cases n <;> first | exact False.elim (active rfl) | intro eq; cases eq

/-- This is exact inequality of ordered rule lists. It does not infer a
language difference from a difference in production structure. -/
theorem same (c : Config) (n : NT) :
    productions c n = rows n ↔ (change n).scope.active c = false := by
  rw [overlay]
  cases h : (change n).scope.active c with
  | false => simp
  | true =>
    have active : (change n).scope ≠ .ordinary := by intro eq; rw [eq] at h; contradiction
    simp [genuine n active]

theorem native (n : NT) : (change n).scope = .native ↔
    n = .NativeFunction ∨ n = .NativeFunctionAccessor := by cases n <;> decide

theorem omitted (n : NT) : listed n = false ↔
    n = .NativeFunction ∨ n = .NativeFunctionAccessor ∨
    n ∈ [NT.FirstCommentLine,.SingleLineHTMLOpenComment,.SingleLineHTMLCloseComment,
      .SingleLineDelimitedComment,.HTMLCloseComment,.SingleLineDelimitedCommentChars,
      .SingleLineNotAsteriskChar,.SingleLinePostAsteriskCommentChars,
      .SingleLineNotForwardSlashOrAsteriskChar,.WhiteSpaceSequence,
      .SingleLineDelimitedCommentSequence,.QuantifiableAssertion,.ExtendedAtom,
      .InvalidBracedQuantifier,.ExtendedPatternCharacter,.SourceCharacterIdentityEscape,
      .ClassControlLetter] := by cases n <;> decide +kernel

theorem plain {c : Config} {n : NT} (off : c.annexB = false) (member : listed n = true) :
    productions c n = rows n := by
  apply (same c n).mpr
  cases h : (change n).scope
  case native =>
    rcases (native n).mp h with rfl|rfl <;> contradiction
  all_goals simp only [Scope.active,off,Bool.false_and]

end Ecma262.Grammar.Summary
