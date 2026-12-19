module

public import Ecma262.Grammar.Notation.Terminals
public import Ecma262.Grammar.Chart.Contextual.Types
public import Ecma262.Grammar.Chart.Failure.Roles

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart
open ASI
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace InsertionStrategy
variable {c : Config} {goal : NT} {args : List Argument} {before rest : Stream}

def hasDo (before : Stream) : Bool := before.any (fun t => t.text.map Fin.val == [100,111])

private theorem do_prefix (path : Reaches c semi rest env .doWhileEnd
    (.word [100,111] :: body) before role restricted kind) : hasDo before := by
  cases path with
  | word bad => contradiction
  | @prior _ _ part suffix _ _ _ _ _ past _ =>
    obtain ⟨t,eq,word⟩ := Notation.word_iff.mp past
    have same : part = [t] := List.append_cancel_right eq
    simp [same,hasDo,word]

private theorem reaches (path : Reaches c semi rest env parent body before role restricted kind)
    (ending : role = .doWhileEnd) (outer : parent ≠ .doWhileEnd) : hasDo before := by
  induction path with
  | word | token => contradiction
  | prior _ _ ih => simp [hasDo,List.any_append] at *; exact Or.inr (ih ending outer)
  | take _ ih | restricted _ ih => exact ih ending outer
  | @call nt r _ _ _ parent _ _ _ _ rule _ _ sub ih =>
    by_cases inner : childRole parent nt = .doWhileEnd
    · have eq : nt = .DoWhileStatement := by
        unfold childRole at inner
        split at inner <;> first | contradiction | rfl | (split at inner <;> contradiction)
      subst nt
      change r ∈ rulesDoWhileStatement at rule
      simp only [rulesDoWhileStatement,List.mem_singleton] at rule
      subst r
      exact do_prefix sub
    · exact ih ending inner

theorem must_have_do (path : atToken c goal args before semi rest .doWhileEnd false kind) :
    hasDo before := reaches path rfl (by decide)

def guided : InsertionStrategy := fun _ before tok =>
  match tok with
  | none => [false,true]
  | some old =>
    if old.lineBefore || old.text.head? == some 125 || (afterRightParen before && hasDo before)
      then [false,true] else [false]

/-- An insertion justified solely by a preceding right parenthesis
must be the actual terminal of a DoWhileStatement. In particular the
prefix must contain a standalone do token, even if ASI changed the
lexical goal for the next input element. -/
theorem guided_keeps_site (i : Nat)
    (oldStep : Longest c g₁ src old oldRest)
    (newStep : Longest c g₂ src chunk newRest)
    (site : BeforeToken c goal args before ⟨chunk,line,pending⟩ rest role)
    (path : atToken c goal args before semi suffix role false kind) :
    true ∈ guided i before (some ⟨old,line,pending⟩) := by
  have right : chunk = [125] → old.head? = some 125 := by
    intro eq
    have parts := oldStep.parts.symm.trans newStep.parts
    cases old with
    | nil => exact (oldStep.nonempty rfl).elim
    | cons p ps =>
      rw [eq] at parts
      exact congrArg List.head? parts
  unfold guided
  dsimp only
  rw [ite_eq_left]
  · simp
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  cases site with
  | offending _ yes =>
    simp only [insertSemicolon,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at yes
    rcases yes.2 with (l|b)|⟨p,rfl⟩
    · exact .inl (.inl l)
    · exact .inl (.inr (right b))
    · exact .inr ⟨p,must_have_do path⟩
  | restricted _ yes => exact .inl (.inl (Bool.and_eq_true_iff.mp yes).2)

end InsertionStrategy
end Ecma262.Grammar.Chart
