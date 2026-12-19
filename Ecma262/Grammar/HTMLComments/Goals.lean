module

public import Ecma262.Grammar.HTMLComments.Close

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.HTMLComments
open TriviaAudit FormatControls

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {c : Config} {g : Goal} {src chunk rest tail : Source} {p : CodePoint}
  {nt : NT} {a : Atom} {body : List Atom}

theorem comment (web : Web c) :
    lexical c .Comment src rest ↔
    lexical c .MultiLineComment src rest ∨ lexical c .SingleLineComment src rest ∨
    lexical c .SingleLineHTMLOpenComment src rest ∨ lexical c .SingleLineHTMLCloseComment src rest ∨
    lexical c .SingleLineDelimitedComment src rest := by
  have grammar : productions c .Comment = rulesComment_B := by
    change (if c.annexB && !c.moduleGoal then _ else _) = _
    exact ite_eq_left web
  unfold lexical
  rw [Notation.alternative_iff,grammar]
  constructor
  · rintro ⟨r,_,mem,_,_,sub,_⟩
    simp only [rulesComment_B,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact .inl sub
    · exact .inr (.inl sub)
    · exact .inr (.inr (.inl sub))
    · exact .inr (.inr (.inr (.inl sub)))
    · exact .inr (.inr (.inr (.inr sub)))
  · rintro (r|r|r|r|r)
    all_goals obtain ⟨sub⟩ := r
    all_goals obtain ⟨part,eq⟩ := sub.suffix
    · exact ⟨_,part,.head _,eq,rfl,⟨sub⟩,rfl⟩
    · exact ⟨_,part,.tail _ (.head _),eq,rfl,⟨sub⟩,rfl⟩
    · exact ⟨_,part,.tail _ (.tail _ (.head _)),eq,rfl,⟨sub⟩,rfl⟩
    · exact ⟨_,part,.tail _ (.tail _ (.tail _ (.head _))),eq,rfl,⟨sub⟩,rfl⟩
    · exact ⟨_,part,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),eq,rfl,⟨sub⟩,rfl⟩

theorem initial (web : Web c) (read : lexical c .HTMLCloseComment src rest) :
    lexical c Goal.initial.nt src rest := by
  have grammar : productions c Goal.initial.nt = rulesInputElementHashbangOrRegExp_B := by
    change (if c.annexB && !c.moduleGoal then _ else _) = _
    exact ite_eq_left web
  unfold lexical
  rw [Notation.alternative_iff,grammar]
  obtain ⟨d⟩ := read
  obtain ⟨part,eq⟩ := d.suffix
  exact ⟨_,part,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
    eq,rfl,⟨d⟩,rfl⟩

/-- This additional alternative is available only at the start
of web-script source. A later occurrence needs the enclosing
SingleLineHTMLCloseComment or MultiLineComment production. -/
theorem initial_iff :
    ⟨[],[.call .HTMLCloseComment []],.always⟩ ∈ productions c g.nt ↔
      g = .initial ∧ Web c := by
  cases g <;> rcases c with ⟨a,b,_⟩ <;> cases a <;> cases b
  all_goals
    first
    | exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ =>
        .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩
    | constructor
      · intro mem
        repeat' (cases mem; rename_i mem)
        cases mem
      · rintro ⟨eq,h⟩; contradiction

def nonMark := [NT.WhiteSpace,.LineTerminator,.LineTerminatorSequence,
    .HashbangComment,.MultiLineComment,.SingleLineComment,.SingleLineHTMLCloseComment,
    .SingleLineDelimitedComment,.SingleLineDelimitedCommentSequence,.WhiteSpaceSequence,
    .IdentifierName,.IdentifierStart,.IdentifierStartChar,.UnicodeIDStart,.PrivateIdentifier,
    .OptionalChainingPunctuator,.RightBracePunctuator,.NumericLiteral,.DecimalLiteral,
    .NonDecimalIntegerLiteral,.DecimalBigIntegerLiteral,.LegacyOctalIntegerLiteral,
    .DecimalIntegerLiteral,.BinaryIntegerLiteral,.OctalIntegerLiteral,.HexIntegerLiteral,
    .NonOctalDecimalIntegerLiteral,.DecimalDigit,.NonZeroDigit,.StringLiteral,.Template,
    .NoSubstitutionTemplate,.TemplateHead,.TemplateSubstitutionTail,.TemplateMiddle,.TemplateTail,
    .RegularExpressionLiteral,.DivPunctuator]

theorem mark_closed (c : Config) (mark : p = 60 ∨ p = 45) :
    ParseFailure.Closed c nonMark p := by
  rcases mark with rfl|rfl <;> rcases c with ⟨a,b,_⟩ <;> cases a <;> cases b <;> rfl

private def short (p : CodePoint) : Rule → Bool
  | ⟨_,[.chars (q::qs)],_⟩ => q != p.val || decide ((q::qs).length ≤ if p == 60 then 3 else 2)
  | _ => false

theorem punctuation (mark : p = 60 ∨ p = 45) (read : lexical c .CommonToken (p::src) rest) :
    (p::src).length ≤ (if p == 60 then 3 else 2) + rest.length := by
  have blocked := mark_closed c mark
  obtain ⟨k,m,h⟩ := choose (choices := [.IdentifierName,.PrivateIdentifier,.Punctuator,
    .NumericLiteral,.StringLiteral,.Template]) rfl read
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try exact False.elim (ParseFailure.Closed.noLexical blocked (by decide) h)
  obtain ⟨k,m,h⟩ := choose (choices := [.OptionalChainingPunctuator,.OtherPunctuator]) rfl h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact False.elim (ParseFailure.Closed.noLexical blocked (by decide) h)
  have all : (productions c .OtherPunctuator).all (short p) := by
    rcases mark with rfl|rfl <;> rfl
  obtain ⟨r,_,m,_,_,sub,_⟩ := Notation.alternative_iff.mp h
  have bounded := List.all_eq_true.mp all r m
  unfold short at bounded
  split at bounded <;> try contradiction
  rename_i q qs cond eq
  obtain ⟨_|⟨v,vs⟩,parts,spell⟩ := Notation.chars_input.mp sub
  · contradiction
  obtain ⟨rfl,rfl⟩ := List.cons.inj parts
  obtain ⟨rfl,rfl⟩ := List.cons.inj spell
  simp at bounded
  simp; omega

end Ecma262.Grammar.HTMLComments
