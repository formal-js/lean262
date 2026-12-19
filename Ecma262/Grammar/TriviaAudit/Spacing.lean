module

public import Ecma262.Grammar.TriviaAudit.Lexeme

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TriviaAudit
open FormatControls Chart
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

private def otherTrivia :=
  [NT.WhiteSpace,.Comment,.HashbangComment,.MultiLineComment,.SingleLineComment,.HTMLCloseComment]

private theorem excludes (c : Config) (off : ¬Web c) {p : CodePoint} (h : Line p) :
    ParseFailure.Closed c otherTrivia p := by
  have test : ([10,13,8232,8233] : Source).all (ParseFailure.Closed {} otherTrivia) = true := by
    decide +kernel
  rcases c with ⟨a,b,_⟩
  cases a <;> cases b <;> first | exact (off rfl).elim | exact List.all_eq_true.mp test _ h

theorem ordinary_line (c : Config) (g : Goal) (off : ¬Web c) {p : CodePoint} (h : Line p)
    (src : Source) : Longest c g (p::src) [p] src := by
  have member : ⟨[],[.call .LineTerminator []],.always⟩ ∈ productions c g.nt := by
    cases g <;> try exact .tail _ (.head _)
    change _ ∈ (if c.annexB && !c.moduleGoal then rulesInputElementHashbangOrRegExp_B
      else rulesInputElementHashbangOrRegExp)
    split <;> exact .tail _ (.head _)
  refine ⟨rfl,by simp,Notation.alternative_iff.mpr
    ⟨_,input [p],member,rfl,rfl,line.mpr ⟨_,rfl,h⟩,rfl⟩,?_,
    fun x => (ParseFailure.Closed.noLexical (lineClosed c h) (by decide) x).elim⟩
  intro tail alternative
  rcases line_trivia h alternative with hit|lt|hit|hit|hit
  case inr.inl =>
    obtain ⟨_,eq,_⟩ := line.mp lt
    rw [(List.cons.inj eq).2]
    exact Nat.le_refl _
  all_goals
    exact (ParseFailure.Closed.noLexical (excludes c off h) (by decide) hit).elim

def spaceFast (c : Config) (g : Goal) : (s : Source) → Option (Lexeme c g s)
  | [] => none
  | p :: rest =>
    if off : (c.annexB && !c.moduleGoal) ≠ true then
      if lt : Line p then
        some (.found [p] rest (ordinary_line c g off lt rest)
          (.isTrue (.inr (.inl (line.mpr ⟨_,rfl,lt⟩)))))
      else if white : p.val = 9 ∨ p.val = 11 ∨ p.val = 12 ∨ p.val = 65279 ∨
          Class.space.accepts p = true then
        have recognized : White p := by rwa [White,space_agreement]
        some (.found [p] rest (white_longest c g recognized rest (fun _ => Bool.eq_false_iff.mpr off))
          (.isTrue (.inl ((white_lexical c p rest rest).mpr ⟨recognized,rfl⟩))))
      else none
    else none

end Ecma262.Grammar.TriviaAudit
