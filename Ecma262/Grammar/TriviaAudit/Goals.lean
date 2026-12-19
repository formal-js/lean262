module

public import Ecma262.Grammar.TriviaAudit.Single

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TriviaAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {c : Config} {g : Goal} {src chunk rest tail : Source} {p : CodePoint}
  {nt : NT} {a : Atom} {body : List Atom}

def restricted := [NT.IdentifierName,.IdentifierStart,.IdentifierStartChar,.UnicodeIDStart,
   .Punctuator,.OtherPunctuator,.OptionalChainingPunctuator,.RightBracePunctuator,.NumericLiteral,
   .DecimalLiteral,.NonDecimalIntegerLiteral,.DecimalBigIntegerLiteral,.LegacyOctalIntegerLiteral,
   .DecimalIntegerLiteral,.BinaryIntegerLiteral,.OctalIntegerLiteral,.HexIntegerLiteral,
   .NonOctalDecimalIntegerLiteral,.DecimalDigit,.NonZeroDigit,.StringLiteral,.Template,
   .NoSubstitutionTemplate,.TemplateHead,.TemplateSubstitutionTail,.TemplateMiddle,.TemplateTail]

def nonHash := restricted ++ [.WhiteSpace,.LineTerminator,.LineTerminatorSequence,.Comment,
  .MultiLineComment,.SingleLineComment,.SingleLineHTMLOpenComment,.SingleLineHTMLCloseComment,
  .SingleLineDelimitedComment,.SingleLineDelimitedCommentSequence,.WhiteSpaceSequence,
  .HTMLCloseComment,.RegularExpressionLiteral,.DivPunctuator]

def nonLine := restricted ++ [.CommonToken,.PrivateIdentifier,.DivPunctuator,.RegularExpressionLiteral]
def nonSlash := restricted ++ [.CommonToken,.PrivateIdentifier,.WhiteSpace,.LineTerminator,
  .LineTerminatorSequence,.SingleLineHTMLOpenComment,.SingleLineHTMLCloseComment,.HashbangComment]

theorem hashClosed (c : Config) : ParseFailure.Closed c nonHash 35 := by
  rcases c with ⟨a,b,_⟩; cases a <;> cases b <;> rfl

theorem slashClosed (c : Config) : ParseFailure.Closed c nonSlash 47 := by
  rcases c with ⟨a,b,_⟩; cases a <;> cases b <;> rfl

theorem lineClosed (c : Config) (h : Line p) : ParseFailure.Closed c nonLine p := by
  simp only [Line,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> rfl

def branch (choices : List NT) (rule : Rule) : Bool :=
  match rule.rhs with
  | [.call n []] => choices.contains n
  | _ => false

theorem choose {choices : List NT} (test : (productions c nt).all (branch choices) = true)
    (read : lexical c nt src rest) : ∃ j ∈ choices, lexical c j src rest := by
  obtain ⟨r,_,m,_,_,sub,_⟩ := Notation.alternative_iff.mp read
  have shape := List.all_eq_true.mp test _ m
  unfold branch at shape
  split at shape
  · rename_i j eq
    rw [eq] at sub
    exact ⟨_,List.contains_iff_mem.mp shape,sub⟩
  · contradiction

def goals (g : Goal) := [NT.WhiteSpace,.LineTerminator,.Comment,.CommonToken,
  .RightBracePunctuator,.TemplateSubstitutionTail,.RegularExpressionLiteral,.DivPunctuator,
  .HTMLCloseComment] ++ if g = .initial then [.HashbangComment] else []

theorem child (g : Goal) (lex : lexical c g.nt src rest) :
    ∃ j ∈ goals g, lexical c j src rest := by
  refine choose ?_ lex
  cases g <;> try rfl
  change (if c.annexB && !c.moduleGoal then rulesInputElementHashbangOrRegExp_B
    else rulesInputElementHashbangOrRegExp).all _ = true
  split <;> rfl

/-- A line at the start of an input element cannot open a token.
With Annex B it can instead open a longer HTML close comment. -/
theorem line_trivia (h : Line p) (read : lexical c g.nt (p::src) rest) :
    trivia c (p::src) rest := by
  obtain ⟨j,m,sub⟩ := child g read
  rw [goals,List.mem_append] at m
  rcases m with m|m
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl sub
    · exact .inr (.inl sub)
    · exact .inr (.inr (.inl sub))
    case inr.inr.inr.inr.inr.inr.inr.inr => exact .inr (.inr (.inr (.inr sub)))
    all_goals exact False.elim (ParseFailure.Closed.noLexical (lineClosed c h) (by decide) sub)
  · split at m <;> simp at m
    subst j
    exact .inr (.inr (.inr (.inl sub)))

private theorem private_bang : ¬lexical c .PrivateIdentifier (35::33::src) rest := by
  intro h
  have shape := (singleton (body := [.chars [35],.call .IdentifierName []]) rfl).mp h
  obtain ⟨mid,part,name⟩ := (seq _).mp shape
  have eq := (fixed [35]).mp part
  have same : 33::src = mid := (List.cons.inj eq).2
  subst mid
  have bad : ParseFailure.Closed c [.IdentifierName,.IdentifierStart,.IdentifierStartChar,.UnicodeIDStart]
      33 := rfl
  exact ParseFailure.Closed.noLexical bad (.head _) name

/-- `#!` cannot be a PrivateIdentifier. Its only matching lexical
production is HashbangComment, available solely at the initial goal. -/
theorem hash_goal : lexical c g.nt (35::33::src) rest ↔
    g = .initial ∧ lexical c .HashbangComment (35::33::src) rest := by
  constructor
  · intro read
    obtain ⟨j,m,sub⟩ := child g read
    rw [goals,List.mem_append] at m
    rcases m with m|m
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals try exact False.elim (ParseFailure.Closed.noLexical (hashClosed c) (by decide) sub)
      obtain ⟨j,m,h⟩ := choose (choices := [.IdentifierName,.PrivateIdentifier,.Punctuator,
        .NumericLiteral,.StringLiteral,.Template]) rfl sub
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first
        | exact False.elim (private_bang h)
        | exact False.elim (ParseFailure.Closed.noLexical (hashClosed c) (by decide) h)
    · split at m <;> simp at m
      subst j
      exact ⟨by assumption,sub⟩
  · rintro ⟨rfl,read⟩; exact goal_hashbang read

theorem length_bound (off : containsLT chunk = false) (stop : EndLine rest)
    (equal : chunk ++ rest = text ++ tail) (other : containsLT text = false) :
    rest.length ≤ tail.length := by
  rcases List.append_eq_append_iff.mp equal with ⟨extra,rfl,rfl⟩|⟨extra,rfl,rfl⟩
  · cases extra with
    | nil => exact Nat.le_refl _
    | cons q more =>
      rw [append,cons,off] at other
      change Line q at stop
      rw [point.mpr stop] at other
      contradiction
  · simp

theorem hash_longest (clean : containsLT chunk = false) (endLine : EndLine rest) :
    Longest c .initial (35::33::(chunk ++ rest)) (35::33::chunk) rest := by
  refine ⟨rfl,by simp,goal_hashbang (hashbang.mpr ⟨_,rfl,clean⟩),?_,
    fun h => False.elim (ParseFailure.Closed.noLexical (hashClosed c) (by decide) h)⟩
  intro other read
  obtain ⟨text,eq,no⟩ := hashbang.mp ((hash_goal (g := .initial)).mp read).2
  exact length_bound clean endLine (List.cons.inj (List.cons.inj eq).2).2 no

end Ecma262.Grammar.TriviaAudit
