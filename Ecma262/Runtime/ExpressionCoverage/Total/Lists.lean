module

public import Ecma262.Runtime.ExpressionCoverage.Total.Rows

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y root : Node} {ctx : Context}
  {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node}
variable {test : Node → Bool} {l : Labels.Context}

/-- The only remaining obligations are actual list items in the
source, retaining their grammar derivation and jump nesting check. -/
def AllItems (c : Config) (test : Node → Bool) (l : Labels.Context) (x : Node) : Prop :=
  ∀ {ts ρ xs}, Within x (.production .StatementListItem ts ρ xs) →
    Retained c .StatementListItem (.production .StatementListItem ts ρ xs) →
    Labels.inspect .nesting (.production .StatementListItem ts ρ xs) l = false →
    test (.production .StatementListItem ts ρ xs) = true

theorem AllItems.down (h : AllItems c test l x) (pos : Within x y) :
    AllItems c test l y := fun child => h (pos.trans child)

theorem listShape {ts : Stream} {ρ : Env} {xs : List Node} (p : Retained c .StatementList (.production .StatementList ts ρ xs))
    (safe : Labels.inspect .nesting (.production .StatementList ts ρ xs) l = false)
    (given : AllItems c test l (.production .StatementList ts ρ xs)) :
    items test (.production .StatementList ts ρ xs) = true := by
  obtain ⟨r,m,h⟩ := row p rfl (by decide)
  change r ∈ [[.call .StatementListItem [.pass .Yield,.pass .Await,.pass .Return]],
    [.call .StatementList [.pass .Yield,.pass .Await,.pass .Return],
     .call .StatementListItem [.pass .Yield,.pass .Await,.pass .Return]]] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with
    | call item rest =>
      cases rest
      rw [items]
      apply given ⟨[0],rfl⟩ item
      change (Labels.inspect .nesting _ l || false) = false at safe
      exact (Bool.or_eq_false_iff.mp safe).1
  · cases h with
    | call prior rest =>
      cases rest with
      | call item last =>
        cases last
        change (Labels.inspect .nesting _ l || (Labels.inspect .nesting _ l || false)) = false at safe
        obtain ⟨a,b⟩ := Bool.or_eq_false_iff.mp safe
        rw [items]
        exact Bool.and_eq_true_iff.mpr ⟨listShape prior a (given.down ⟨[0],rfl⟩),
          given ⟨[1],rfl⟩ item (Bool.or_eq_false_iff.mp b).1⟩
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

end Ecma262.Runtime.ExpressionCoverage.Total
