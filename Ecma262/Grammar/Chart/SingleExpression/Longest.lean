module

public import Ecma262.Grammar.Chart.SingleExpression.Bound

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.SingleExpression
open TriviaAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {c : Config} {g : Goal} {src rest more : Source}

/-- The three lexical goals that permit a RegularExpressionLiteral. -/
def RegexpGoal (g : Goal) : Prop := g = .initial ∨ g = .regexp ∨ g = .regexpOrTail

private theorem alternatives (ok : RegexpGoal g) (read : lexical c g.nt (47::src) rest) :
    lexical c .RegularExpressionLiteral (47::src) rest ∨ trivia c (47::src) rest := by
  have check : (productions c g.nt).all (branch
      (.RegularExpressionLiteral :: .Comment :: .HTMLCloseComment :: nonSlash)) := by
    rcases ok with rfl|rfl|rfl
    · rcases c with ⟨_|_,_|_,_,_,_,_⟩ <;> rfl
    · rfl
    · rfl
  obtain ⟨nt,mem,sub⟩ := choose check read
  simp only [List.mem_cons] at mem
  rcases mem with rfl|rfl|rfl|other
  · exact .inl sub
  · exact .inr (.inr (.inr (.inl sub)))
  · exact .inr (.inr (.inr (.inr (.inr sub))))
  · exact (ParseFailure.Closed.noLexical (slashClosed c) other sub).elim

private theorem notComment (h : lexical c .RegularExpressionLiteral (47::src) rest)
    (comment : trivia c (47::src) more) (eq : 47::src = part ++ more)
    (positive : part ≠ []) : False := by
  cases part with
  | nil => contradiction
  | cons p ps =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    obtain ⟨q,_,eq,mark⟩ := LexicalDeterminism.trivia_boundary comment rfl
      (chunk := 47::ps) rfl
    cases (List.cons.inj eq).2
    exact LexicalDeterminism.no_regexp mark h

/-- A real expression token excludes comments, including the Annex B
HTML alternatives, and its own lexical grammar certifies maximality. -/
theorem maximal (ok : RegexpGoal g) (h : lexical c .RegularExpressionLiteral (47::src) rest)
    (eq : 47::src = (47::part) ++ rest) (boundary : Bound.stop rest = true) :
    Longest c g (47::src) (47::part) rest ∧ ¬trivia c (47::src) rest := by
  refine ⟨⟨eq,List.cons_ne_nil _ _,?_,?_,?_⟩,fun skip => notComment h skip eq (List.cons_ne_nil _ _)⟩
  · have mem : ⟨[],[.call .RegularExpressionLiteral []],.always⟩ ∈ productions c g.nt := by
      rcases ok with rfl|rfl|rfl
      · rcases c with ⟨_|_,_|_,_,_,_,_⟩ <;> exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
    exact Notation.alternative_iff.mpr ⟨_,input (47::part),mem,by rw [eq];exact List.map_append,
      rfl,h,rfl⟩
  · intro other read
    rcases alternatives ok read with re|skip
    · exact Bound.maximal h boundary re
    have cut : ∃ x, 47::src = x ++ other := by
      rcases skip with a|a|a|a|a <;> exact suffix a
    obtain ⟨x,cut⟩ := cut
    cases x with
    | nil =>
      rw [List.nil_append] at cut
      rw [←cut,eq,List.length_append]
      omega
    | cons => exact (notComment h skip cut (List.cons_ne_nil _ _)).elim
  · exact fun number => (ParseFailure.Closed.noLexical (slashClosed c)
      (nt := .NumericLiteral) (by decide) number).elim

end Ecma262.Grammar.Chart.SingleExpression
