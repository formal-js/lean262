module

public import Ecma262.Runtime.ExpressionCoverage.Total.Items
public import Ecma262.Runtime.StatementAudit.Fragment

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y root : Node} {ctx : Context}
  {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node}
open Nested (Site)
namespace Scripts

def direct := StatementAudit.Flow.direct StatementAudit.Fragment.item

theorem lifted (tag : k ≠ .StatementListItem) (all : ∀ y ∈ xs, direct y = true) :
    direct (.production k ts ρ xs) = true := by
  unfold direct StatementAudit.Flow.direct
  rw [Node.fold,Supplemental.fold_children]
  change (if (some k == some NT.StatementListItem) then _ else (xs.map direct).all id) = true
  rw [ite_eq_right (fun h => tag (Option.some.inj (beq_iff_eq.mp h)))]
  exact List.all_eq_true.mpr fun _ m => by obtain ⟨z,h,rfl⟩ := List.mem_map.mp m; exact all _ h

theorem entryPoint (ready : Cleared ctx) (site : Site ctx (.production .StatementListItem ts ρ xs))
    (safe : Labels.inspect .nesting (.production .StatementListItem ts ρ xs) {} = false) :
    direct (.production .StatementListItem ts ρ xs) = true := by
  have special : Nested.special (.production .StatementListItem ts ρ xs) = true →
      direct (.production .StatementListItem ts ρ xs) = true := by
    intro yes
    exact Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr
      (.inr (Bool.and_eq_true_iff.mpr ⟨yes,specialChildren site (allItems ready site) yes⟩))))
  obtain ⟨_,p⟩ := generated site
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;> cases h <;> rename_i last <;> cases last
  · rename_i ys us σ _
    cases yes : isLabelledFunction (.production .Statement us σ ys)
    · exact Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr
        (.inl (control ready (site.down ⟨[0],rfl⟩) (Bool.or_eq_false_iff.mp safe).1 yes))))
    · exact special (Bool.or_eq_true_iff.mpr (.inr (Hoist.labelled site yes)))
  · obtain ⟨_,gen⟩ := generated (site.down ⟨[0],rfl⟩)
    obtain ⟨a,m,h⟩ := row gen rfl (by decide)
    change a ∈ [_,_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> cases h <;> rename_i _ _ _ _ rem _ <;> cases rem
    · exact special (by simp [Nested.special,Hoist.declaration site])
    · exact special (by simp [Nested.special,Hoist.localClass site])
    · rfl

end Scripts
end Ecma262.Runtime.ExpressionCoverage.Total
