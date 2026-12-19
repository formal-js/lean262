module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Body

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists
open Grammar ScriptSyntax LoopAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- An extensible family of statement list items with no open control
targets. Syntax alone must decide membership. The proof must work at
any path and in either tail context, including inside nested functions. -/
structure Family where
  accepts : Node → Bool
  compile : ∀ {ctx : Context} {root : Node}, ParameterOperands.Supply ctx root →
    StaticSeries.Checked root → Supplied ctx accepts root
  closed : ∀ {x : Node}, accepts x = true → ∀ q l, Labels.inspect q x l = false

def Family.union (a b : Family) : Family where
  accepts x := a.accepts x || b.accepts x
  compile s checked x pos valid h := by
    rcases Bool.or_eq_true_iff.mp h with left|right
    · exact a.compile s checked x pos valid left
    · exact b.compile s checked x pos valid right
  closed h := by
    rcases Bool.or_eq_true_iff.mp h with left|right
    · exact a.closed left
    · exact b.closed right


namespace Family
variable {a b : Family} {x : Node}

theorem extend_items (incl : ∀ x, a.accepts x = true → b.accepts x = true)
    (yes : items a.accepts x = true) : items b.accepts x = true := by
  fun_induction items a.accepts x
  · rw [items]; exact incl _ yes
  · rename_i ih
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp yes
    rw [items,ih left,incl _ right]; rfl
  · contradiction

theorem extend_body (incl : ∀ x, a.accepts x = true → b.accepts x = true)
    (yes : body a.accepts x = true) : body b.accepts x = true := by
  have keep {x : Node} (h : ordinary a.accepts x = true) : ordinary b.accepts x = true := by
    unfold ordinary at h
    split at h <;> first | contradiction | rfl | exact extend_items incl h
  unfold body at yes ⊢
  split at yes <;> exact keep yes

theorem list_closed (yes : items a.accepts x = true) : ∀ q l, Labels.inspect q x l = false := by
  fun_induction items a.accepts x
  · rename_i t e last
    intro q l
    change (Labels.inspect q last l || false) = false
    rw [a.closed yes]; rfl
  · rename_i t e prior last ih
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp yes
    intro q l
    let clear := Labels.clearPending q l
    change (Labels.inspect q prior clear || (Labels.inspect q last clear || false)) = false
    rw [ih left,a.closed right]; rfl
  · contradiction

theorem ordinary_closed (yes : ordinary a.accepts x = true) : ∀ q l, Labels.inspect q x l = false := by
  unfold ordinary at yes
  split at yes
  · intros; rfl
  · rename_i y
    intro q l
    change ((Labels.inspect q y l || false) || false) = false
    rw [list_closed yes]; rfl
  · contradiction

theorem body_closed (yes : body a.accepts x = true) : ∀ q l, Labels.inspect q x l = false := by
  unfold body at yes
  split at yes
  all_goals try exact ordinary_closed yes
  all_goals
    rename_i code
    intro q l
    change (Labels.inspect q code l || false) = false
    rw [ordinary_closed yes]; rfl

theorem labels (yes : body a.accepts x = true) (cfg : Config) : validLabelsFor cfg x = true := by
  simp only [validLabelsFor,validLabels,containsDuplicateLabels,containsUndefinedBreakTarget,
    containsUndefinedContinueTarget,body_closed yes]
  rfl

end Family
end Ecma262.Runtime.ExpressionCoverage.FunctionLists
