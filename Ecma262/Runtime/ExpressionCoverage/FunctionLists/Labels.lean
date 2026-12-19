module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Body

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists
open Grammar ScriptSyntax LoopAudit FunctionBody
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {x : Node}

theorem item_closed (yes : direct x = true) : ∀ q l, Labels.inspect q x l = false := by
  intro q l
  rcases Bool.or_eq_true_iff.mp yes with simple|decl
  · unfold Series.item at simple
    split at simple <;> try contradiction
    split at simple <;> first | rfl | contradiction
  · rcases Bool.or_eq_true_iff.mp decl with decl|decl
    · unfold StaticSeries.declaration at decl
      split at decl <;> first | rfl | contradiction
    · unfold StaticSeries.Resources.resource at decl
      split at decl <;> first | rfl | contradiction

theorem list_closed (yes : items direct x = true) : ∀ q l, Labels.inspect q x l = false := by
  fun_induction items direct x
  · rename_i u e last
    intro q l
    change (Labels.inspect q last l || false) = false
    rw [item_closed yes]
    rfl
  · rename_i u e prior last ih
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
    intro q l
    let clear := Labels.clearPending q l
    change (Labels.inspect q prior clear || (Labels.inspect q last clear || false)) = false
    rw [ih a, item_closed b]
    rfl
  · contradiction

theorem ordinary_closed (yes : ordinary direct x = true) : ∀ q l, Labels.inspect q x l = false := by
  unfold ordinary at yes
  split at yes
  · intros; rfl
  · rename_i y
    intro q l
    change ((Labels.inspect q y l || false) || false) = false
    rw [list_closed yes]; rfl
  · contradiction

theorem closed (yes : body direct x = true) : ∀ q l, Labels.inspect q x l = false := by
  unfold body at yes
  split at yes
  all_goals try exact ordinary_closed yes
  all_goals
    rename_i code
    intro q l
    change (Labels.inspect q code l || false) = false
    rw [ordinary_closed yes]
    rfl

theorem labels (yes : body direct x = true) (cfg : Config) : validLabelsFor cfg x = true := by
  simp only [validLabelsFor,validLabels,containsDuplicateLabels,containsUndefinedBreakTarget,
    containsUndefinedContinueTarget,closed yes]
  rfl

end Ecma262.Runtime.ExpressionCoverage.FunctionLists
