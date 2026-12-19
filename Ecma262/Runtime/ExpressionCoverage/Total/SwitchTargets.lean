module

public import Ecma262.Runtime.ExpressionCoverage.Total.Site
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch.Paths

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar FunctionLists Flow
open Switch (forward targets branches)

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {k : NT} {x y : Node} {l : Labels.Context}
  {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs : List Node}

/-- This is the entire set of nodes crossed by the switch traversal.
For the nesting check, clearing pending labels is the identity. Only a
switch itself installs a new target, and it leaves iteration unchanged. -/
private theorem forwardEq (go : forward k xs = true) :
    Labels.inspect .nesting (.production k ts ρ xs) l =
      (xs.map (Labels.inspect .nesting)).any
        (· (if k = .SwitchStatement then {l with inSwitch := true} else l)) := by
  unfold Labels.inspect
  rw [Node.fold,Supplemental.fold_children]
  unfold forward at go
  split at go <;> first | contradiction | rfl | skip
  all_goals
    dsimp only [Labels.clearPending,Labels.illegalBody,Id.run,pure]
    simp only [ite_self]
    rfl

private theorem follows (go : forward k xs = true)
    (safe : Labels.inspect .nesting (.production k ts ρ xs) l = false) (mem : y ∈ xs) :
    Labels.inspect .nesting y (if k = .SwitchStatement then {l with inSwitch := true} else l) =
      false := by
  rw [forwardEq go] at safe
  simp only [List.any_map,List.any_eq_false,Bool.not_eq_true,Function.comp_apply] at safe
  exact safe y mem

/-- Each emitted target passes IsLabelledFunction with result false and
is visited in the same switch context. This does not require assumptions
on the grammar containing it, including the grammar of its children. -/
theorem switchInner (on : l.inSwitch = true)
    (safe : Labels.inspect .nesting x l = false) (mem : y ∈ targets x) :
    Labels.inspect .nesting y l = false ∧ isLabelledFunction y = false := by
  induction x using Supplemental.childrenInduction with
  | step x ih =>
    cases x with
    | terminal | token => simp [targets] at mem
    | production k ts ρ xs =>
      rw [targets] at mem
      split at mem
      · rename_i go
        obtain ⟨p,_,next⟩ := List.mem_flatMap.mp mem
        have down := follows go safe p.property
        have update : {l with inSwitch := true} = l := by rw [← on]
        rw [update,ite_self] at down
        exact ih _ p.property down next
      split at mem
      · rename_i emit
        cases List.mem_singleton.mp mem
        exact ⟨safe,emit.2⟩
      · contradiction

theorem switchTarget
    (safe : Labels.inspect .nesting (.production .Statement ts ρ
      [.production .BreakableStatement us σ [.production .SwitchStatement vs τ xs]]) l = false)
    (mem : y ∈ branches (.production .Statement ts ρ
      [.production .BreakableStatement us σ [.production .SwitchStatement vs τ xs]])) :
    Labels.inspect .nesting y {l with inSwitch := true} = false ∧
      isLabelledFunction y = false := by
  change ((Labels.inspect .nesting (.production .SwitchStatement vs τ xs) l || false) ||
    false) = false at safe
  simp only [Bool.or_false] at safe
  change y ∈ targets (.production .SwitchStatement vs τ xs) at mem
  rw [targets.eq_def] at mem
  have go : forward .SwitchStatement xs = true := rfl
  simp only [go,ite_true] at mem
  obtain ⟨p,_,inside⟩ := List.mem_flatMap.mp mem
  exact switchInner rfl (follows go safe p.property) inside

end Ecma262.Runtime.ExpressionCoverage.Total
