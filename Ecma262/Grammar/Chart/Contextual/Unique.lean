module

public import Ecma262.Grammar.Chart.Contextual

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart

open ASI

variable {c : Config} {goal : NT} {args : List Argument} {before : Stream}
  {first : Bool} {pending src : Source}

private theorem discard_excludes_emit
    (ctx : lexicalContext c goal args before first r t)
    (step : Longest c (chooseGoal first r t) src chunk rest)
    (skip : trivia c src rest)
    (ctx' : lexicalContext c goal args (whenInserted ins before) first r' t')
    (probe : ins = true → lookaheadAtInsertion c goal args before first pending src chunk')
    (step' : Longest c (chooseGoal first r' t') src chunk' rest')
    (keep : ¬trivia c src rest') : False := by
  cases ins with
  | false =>
    rw [lexicalContext.unique ctx ctx'] at step
    obtain ⟨_,rfl⟩ := step.unique step'
    exact keep skip
  | true =>
    obtain ⟨_,_,_,_,oldctx,oldstep,oldkeep,_⟩ := probe rfl
    rw [lexicalContext.unique ctx oldctx] at step
    obtain ⟨_,rfl⟩ := step.unique oldstep
    exact oldkeep skip

private theorem emit_injective
    (eq : emitMask a ++ xs = emitMask b ++ ys) : a = b ∧ xs = ys := by
  cases a <;> cases b <;> simp_all [emitMask]

/-- Even if context bits were never computed, the source and the complete
insertion mask uniquely determine the token stream and its leading trivia.
In the discard/insert case, use the *original* lookahead certificate. -/
theorem lexed_unique
    (left : Lexed c goal args before first pending gs src xs marks)
    (right : Lexed c goal args before first pending gs' src ys marks')
    (same : marks = marks') : xs = ys := by
  induction left generalizing gs' ys marks' with
  | eof =>
    cases right with
    | eof => rfl
    | discard _ step _ _ | emit _ _ step _ _ =>
      exact False.elim (Nat.not_lt_zero _ (ContextSearch.progress step))
  | discard ctx step skip _ ih =>
    cases right with
    | eof => exact False.elim (Nat.not_lt_zero _ (ContextSearch.progress step))
    | discard ctx' step' _ tail =>
      rw [lexicalContext.unique ctx ctx'] at step
      obtain ⟨rfl,rfl⟩ := step.unique step'
      exact ih tail same
    | emit ctx' probe step' keep _ =>
      exact False.elim (discard_excludes_emit ctx step skip ctx' probe step' keep)
  | emit ctx probe step keep _ ih =>
    cases right with
    | eof => exact False.elim (Nat.not_lt_zero _ (ContextSearch.progress step))
    | discard ctx' step' skip _ =>
      exact False.elim (discard_excludes_emit ctx' step' skip ctx probe step keep)
    | emit ctx' _ step' _ tail =>
      obtain ⟨rfl,rfl⟩ := emit_injective same
      rw [lexicalContext.unique ctx ctx'] at step
      obtain ⟨rfl,rfl⟩ := step.unique step'
      rw [ih tail rfl]

/-- Reconstruction uses the mask rather than the spelling of any token. -/
def replay : List Bool → Stream → Option Stream
  | [], [] => some []
  | [], _ :: _ => none
  | true :: marks,input => (replay marks input).map (semi :: ·)
  | false :: marks,t :: input => (replay marks input).map (t :: ·)
  | false :: _,[] => none

theorem Augmented.replay (path : Augmented original tokens marks) :
    Chart.replay marks original = some tokens := by
  induction path with
  | finish | eof => rfl
  | emit ins t _ ih => cases ins <;> simp [Chart.replay,emitMask,emitTokens,ih]

theorem Augmented.of_steps
    (steps : Steps c goal args before original tokens marks rs) :
    Augmented original tokens marks := by
  induction steps with
  | finish => exact .finish
  | eof => exact .eof
  | copy _ _ ih => exact .emit false _ ih
  | insert _ _ ih => exact .emit true _ ih

theorem Augmented.unique (a : Augmented original xs marks) (b : Augmented original ys marks) :
    xs = ys := Option.some.inj (a.replay.symm.trans b.replay)

theorem ContextualFrom.agrees {tokens : Stream}
    (result : ContextualFrom c goal args before first pending src)
    (steps : Steps c goal args before result.original tokens result.marks rs) :
    result.tokens = tokens :=
  result.aligned.unique (.of_steps steps)

theorem ContextualFrom.unique
    (left right : ContextualFrom c goal args before first pending src)
    (same : left.marks = right.marks) :
    left.original = right.original ∧ left.tokens = right.tokens := by
  have original := lexed_unique left.lexed right.lexed same
  refine ⟨original,Option.some.inj ?_⟩
  rw [← left.aligned.replay,← right.aligned.replay,original,same]

end Ecma262.Grammar.Chart
