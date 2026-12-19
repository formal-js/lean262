module

public import Ecma262.Runtime.ExpressionCoverage.Total.Walk

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y root : Node} {ctx : Context}
  {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node}
open Nested (Site walk checked)

theorem specialChildren (site : Site ctx x) (given : SmallerItems x)
    (ok : Nested.special x = true) : x.children.all walk = true := by
  rcases Bool.or_eq_true_iff.mp ok with old|lab
  · rcases Bool.or_eq_true_iff.mp old with decl|cls
    · unfold Nested.declaration at decl
      split at decl <;> first | contradiction | exact immediate site given rfl
    · unfold Nested.localClass at cls
      split at cls <;> first | contradiction | exact immediate site given rfl
  unfold Nested.labelled at lab
  split at lab
  · exact Bool.and_eq_true_iff.mpr ⟨labels (site.down ⟨[0],rfl⟩)
      (smaller given ⟨[0],rfl⟩) lab,rfl⟩
  · contradiction

theorem eligibleChildren (site : Site ctx x) (given : SmallerItems x)
    (ok : Nested.eligible x = true) : x.children.all walk = true := by
  unfold Nested.eligible at ok
  split at ok
  · rename_i tag
    have good : detached x = true := by unfold detached;rw [beq_iff_eq.mp tag];rfl
    exact immediate site given (boundary site good (by rw [beq_iff_eq.mp tag];decide)
      (by rw [beq_iff_eq.mp tag];decide))
  split at ok
  · rename_i tag
    cases x with
    | terminal | token => rw [Nested.chain.eq_def] at ok;contradiction
    | production =>
      cases Option.some.inj (beq_iff_eq.mp tag)
      have done := labels site given ok
      rw [Nested.equation,ite_eq_right (by intro h; contradiction)] at done
      exact (Bool.and_eq_true_iff.mp done).2
  · exact specialChildren site given ok

theorem check (site : Site ctx x) (given : SmallerItems x) : checked x = true := by
  induction x using WellFounded.induction (measure (fun node : Node => sizeOf node)).wf
  rename_i x ih
  rw [Nested.checked_eq]
  refine Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr ?_⟩
  · cases e : Nested.eligible x
    · rfl
    · exact eligibleChildren site given e
  · intro y mem
    have pos := (Within.self _).child mem
    exact ih y pos.smaller (site.down pos.position) (smaller given pos.position)

end Ecma262.Runtime.ExpressionCoverage.Total
