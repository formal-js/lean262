module

public import Ecma262.Grammar.Labels

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
variable {strong weak : Config} {x : Node}

namespace Labels

/-- Decoding and the Yield and Await grammar parameters are unchanged.
Only the strict-mode part of the reserved-name check can relax. -/
theorem identifier_weaken {s t moduleGoal : Bool}
    (ok : validIdentifier s moduleGoal x = true)
    (strict : t = true → s = true) : validIdentifier t moduleGoal x = true := by
  cases t <;> cases s
  · exact ok
  · unfold validIdentifier at *
    cases x <;> try contradiction
    dsimp only [Id.run,pure] at *
    split at ok
    · simp only [Bool.true_or,Bool.false_or,Bool.or_true,Bool.or_false,Bool.and_true,Bool.true_and,
        Bool.false_and,Bool.and_false,Bool.false_eq_true,ite_false,Bool.and_eq_true,and_false,
        and_true] at *
      split at ok <;> try contradiction
      rename_i notYield
      split at ok <;> try contradiction
      rename_i notAwait
      simp only [notYield,notAwait,Bool.false_eq_true,false_and,ite_false] at ok ⊢
      repeat' first | assumption | contradiction | split at ok
    · contradiction
  · contradiction
  · exact ok

theorem badLabel_weaken (ok : badLabel (.syntax strong) x = false)
    (strict : weak.strict = true → strong.strict = true)
    (goal : weak.moduleGoal = strong.moduleGoal) : badLabel (.syntax weak) x = false := by
  simp only [badLabel,Bool.not_eq_false',goal] at *
  apply identifier_weaken ok
  intro h
  exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp h).imp_left strict)

theorem jump_weaken {c : Context} {isContinue : Bool}
    (ok : jump (.syntax strong) c isContinue x = false)
    (strict : weak.strict = true → strong.strict = true)
    (goal : weak.moduleGoal = strong.moduleGoal) :
    jump (.syntax weak) c isContinue x = false := by
  unfold jump at *
  generalize x.children.find? (·.symbol == some .LabelIdentifier) = target at *
  cases target with
  | none => rfl
  | some label => exact badLabel_weaken ok strict goal

theorem fold_once (step : Node → List α → α) (x : Node) :
    x.fold step = step x (x.children.map (Node.fold step)) := by
  have h (xs : List Node) : Node.foldChildren step xs = xs.map (Node.fold step) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [Node.foldChildren,List.map_cons,ih]
  cases x <;> simp only [Node.fold,Node.children,h,List.map_nil]

private theorem visit_weaken {xs : List Node} {c : Context}
    (ih : ∀ child ∈ xs, ∀ s, inspect (.syntax strong) child s = false →
      inspect (.syntax weak) child s = false)
    (ok : (xs.map (inspect (.syntax strong))).any (· c) = false) :
    (xs.map (inspect (.syntax weak))).any (· c) = false := by
  simp only [List.any_map,List.any_eq_false,Bool.not_eq_true,Function.comp_apply] at ok ⊢
  exact fun y m => ih y m c (ok y m)

private theorem conditional {b p q : Bool} (ok : (if b then true else p) = false)
    (next : p = false → q = false) : (if b then true else q) = false := by
  cases b
  · exact next ok
  · contradiction

private theorem step {c : Context}
    (strict : weak.strict = true → strong.strict = true)
    (annex : weak.annexB = strong.annexB) (goal : weak.moduleGoal = strong.moduleGoal)
    (ih : ∀ child ∈ x.children, ∀ s, inspect (.syntax strong) child s = false →
      inspect (.syntax weak) child s = false)
    (ok : inspect (.syntax strong) x c = false) : inspect (.syntax weak) x c = false := by
  have descend := fun {s} => @visit_weaken strong weak x.children s ih
  unfold inspect at ok ⊢
  rw [fold_once] at ok ⊢
  generalize hs : x.children.map _ = high at ok
  generalize hw : x.children.map _ = low at ⊢
  have down : ∀ {s}, high.any (· s) = false → low.any (· s) = false := by
    rw [←hs,←hw]; exact @descend
  dsimp only [clearPending,Id.run,pure] at ok ⊢
  have len : high.length = low.length := by rw [←hs,←hw,List.length_map,List.length_map]
  simp only [len] at ok
  clear hs hw ih descend len
  generalize x.symbol = tag at ok ⊢
  cases tag with
  | none => rfl
  | some nt =>
    cases nt <;> first | rfl | exact down ok | dsimp only at ok ⊢

    case ContinueStatement => exact jump_weaken ok strict goal
    case BreakStatement => exact jump_weaken ok strict goal
    case WithStatement =>
      split at ok <;> try contradiction
      rename_i legal
      rw [goal,show illegalBody (.syntax weak) x = illegalBody (.syntax strong) x from rfl]
      split
      · rename_i bad
        simp only [Bool.or_eq_true] at legal bad
        exact False.elim (legal (bad.imp_left (Or.imp_left strict)))
      · exact down ok
    case LabelledStatement =>
      split at ok <;> try contradiction
      rename_i name existsName
      split at ok <;> try contradiction
      rename_i legal
      have good := badLabel_weaken (Bool.eq_false_iff.mpr legal) strict goal
      simp only [good,Bool.false_eq_true,ite_false]
      split at ok <;> try contradiction
      rename_i label decoded
      exact down ok
    case LabelledItem =>
      split
      · rename_i found
        rw [ite_eq_left found] at ok
        rw [goal,annex]
        simp only [Bool.or_eq_false_iff] at ok ⊢
        exact ⟨⟨ok.1.1,Bool.eq_false_iff.mpr (fun h => by
          have := strict h
          rw [ok.1.2] at this
          contradiction)⟩,ok.2⟩
      · rename_i absent
        rw [ite_eq_right absent] at ok
        exact down ok
    all_goals exact conditional ok down

/-- Traversal is monotone for any inherited context, including inside a
chain of labels. No grammar well-formedness hypothesis is needed. -/
theorem inspect_weaken {c : Context}
    (ok : inspect (.syntax strong) x c = false)
    (strict : weak.strict = true → strong.strict = true)
    (annex : weak.annexB = strong.annexB) (goal : weak.moduleGoal = strong.moduleGoal) :
    inspect (.syntax weak) x c = false := by
  revert c ok
  induction x using Node.rec (motive_2 := fun xs =>
    ∀ y ∈ xs, ∀ s, inspect (.syntax strong) y s = false → inspect (.syntax weak) y s = false) with
  | terminal =>
    intro c _
    rfl
  | token _ _ _ ih | production _ _ _ _ ih =>
    intro s done
    apply step strict annex goal _ done
    exact ih
  | nil _ h => cases h
  | cons x xs ih tail y h s done =>
    rcases List.mem_cons.mp h with rfl|m
    · exact ih done
    · exact tail _ m s done

end Labels

/-- The other four label checks do not depend on the syntax mode. -/
theorem validLabelsFor_weaken (h : validLabelsFor strong x = true)
    (strict : weak.strict = true → strong.strict = true)
    (annex : weak.annexB = strong.annexB) (goal : weak.moduleGoal = strong.moduleGoal) :
    validLabelsFor weak x = true := by
  simp only [validLabelsFor,Bool.and_eq_true,Bool.not_eq_true'] at h ⊢
  exact ⟨h.1,Labels.inspect_weaken h.2 strict annex goal⟩

theorem validLabelsFor_loose {cfg : Config} (h : validLabelsFor {cfg with strict := true} x = true) :
    validLabelsFor {cfg with strict := false} x = true :=
  validLabelsFor_weaken h (fun _ => rfl) rfl rfl

end Ecma262.Grammar
