module

public import Ecma262.Runtime.ExpressionCoverage.Total.Entries
public import Ecma262.Runtime.ExpressionCoverage.Total.Exceptions

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y root : Node} {ctx : Context}
  {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node}
open Nested (Site eligible)
variable {l : Labels.Context}

theorem series {ts : Stream} {ρ : Env} {xs : List Node}
    (site : Site ctx (.production .StatementList ts ρ xs))
    (safe : Labels.inspect .nesting (.production .StatementList ts ρ xs) l = false)
    (off : l.inSwitch = false) (ih : Shorter (.production .StatementList ts ρ xs)) :
    traverses l (.production .StatementList ts ρ xs) = true := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with
    | call _ last =>
      cases last
      rw [traverses,Flow.treeUsing]
      exact entry (site.down ⟨[0],rfl⟩) (Bool.or_eq_false_iff.mp safe).1 off (ih.down ⟨[0],rfl⟩)
  · cases h with
    | call _ rest =>
      cases rest with
      | call _ last =>
        cases last
        rw [traverses,Flow.treeUsing]
        obtain ⟨a,b⟩ := Bool.or_eq_false_iff.mp safe
        exact Bool.and_eq_true_iff.mpr
          ⟨series (site.down ⟨[0],rfl⟩) a off (ih.down ⟨[0],rfl⟩),
           entry (site.down ⟨[1],rfl⟩) (Bool.or_eq_false_iff.mp b).1 off (ih.down ⟨[1],rfl⟩)⟩
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

theorem block (site : Site ctx (.production .Statement ts ρ [.production .BlockStatement us σ xs]))
    (safe : Labels.inspect .nesting (.production .Statement ts ρ [.production .BlockStatement us σ xs]) l = false)
    (off : l.inSwitch = false) (ih : Shorter (.production .Statement ts ρ [.production .BlockStatement us σ xs])) :
    traverses l (.production .Statement ts ρ [.production .BlockStatement us σ xs]) = true := by
  obtain ⟨_,p⟩ := generated (site.down ⟨[0],rfl⟩)
  obtain ⟨_,_,_,rfl,inside⟩ := oneCall (j := .Block) (args := [.pass .Yield,.pass .Await,.pass .Return]) p rfl (by decide) rfl
  obtain ⟨a,m,h⟩ := row inside rfl (by decide)
  change a ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;> cases h <;> rename_i rest <;> cases rest
  · rename_i done; cases done; rw [traverses,Flow.treeUsing]
  · rename_i last;cases last;rename_i done;cases done
    change (((false || (Labels.inspect .nesting _ l || (false || false))) || false) || false) = false at safe
    simp only [Bool.or_false,Bool.false_or] at safe
    rw [traverses,Flow.treeUsing,Bool.or_true,Bool.true_and]
    exact series (site.down ⟨[0,0,1],rfl⟩) safe off (ih.down ⟨[0,0,1],rfl⟩)

theorem protectedRegion (site : Site ctx (.production .Statement ts ρ [.production .TryStatement us σ xs]))
    (safe : Labels.inspect .nesting (.production .Statement ts ρ [.production .TryStatement us σ xs]) l = false)
    (off : l.inSwitch = false) (ih : Shorter (.production .Statement ts ρ [.production .TryStatement us σ xs])) :
    traverses l (.production .Statement ts ρ [.production .TryStatement us σ xs]) = true := by
  rw [traverses,Flow.treeUsing,ite_eq_left rfl,(tryChecks site).1,Bool.true_and]
  refine List.all_eq_true.mpr ?_
  rintro ⟨y,m⟩ _
  have loc := (Flow.Exceptions.below m).position
  obtain ⟨_,_,_,rfl⟩ := Flow.Exceptions.production m
  exact series (site.down loc) (tryList safe m) off (ih.down loc)

end Ecma262.Runtime.ExpressionCoverage.Total
