module

public import Ecma262.Runtime.ExpressionCoverage.Total.Region

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y root : Node} {ctx : Context}
  {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node}
open Nested (Site walk)

theorem notItem (ok : detached x = true) : x.symbol ≠ some .StatementListItem := by
  intro e
  unfold detached at ok
  rw [e] at ok
  contradiction

/-- Until a function or static body is entered, no statement-list item
is reachable. At that boundary, use the fresh nesting check. -/
theorem detachedWalk (site : Site ctx x) (given : SmallerItems x) (ok : detached x = true) :
    walk x = true := by
  induction x using WellFounded.induction (measure (fun node : Node => sizeOf node)).wf
  rename_i x ih
  by_cases body : x.symbol = some .FunctionBody
  · exact region site given (.inl body)
  by_cases init : x.symbol = some .ClassStaticBlockBody
  · exact region site given (.inr init)
  apply descend site (notItem ok)
  intro y mem
  have pos := (Within.self _).child mem
  exact ih y pos.smaller (site.down pos.position) (smaller given pos.position)
    (List.all_eq_true.mp (boundary site ok body init) _ mem)

theorem immediate (site : Site ctx x) (given : SmallerItems x)
    (ok : x.children.all detached = true) : x.children.all walk = true := by
  refine List.all_eq_true.mpr ?_
  intro y mem
  have loc := ((Within.self _).child mem).position
  exact detachedWalk (site.down loc) (smaller given loc) (List.all_eq_true.mp ok _ mem)

theorem terminal {ts : Grammar.Stream} : walk (.terminal ts) = true := rfl

theorem labels {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
    (site : Site ctx (.production .Statement ts ρ xs))
    (given : SmallerItems (.production .Statement ts ρ xs))
    (shape : Nested.chain (.production .Statement ts ρ xs) = true) :
    walk (.production .Statement ts ρ xs) = true := by
  rw [Nested.chain.eq_def] at shape
  split at shape <;> subst_vars
  · rename_i eq
    cases eq
    apply unary site (by decide)
    have sub := site.down ⟨[0],rfl⟩
    apply descend sub (by simp [Node.symbol])
    intro y mem
    rcases List.mem_cons.mp mem with rfl|rest
    · exact detachedWalk (site.down ⟨[0,0],rfl⟩) (smaller given ⟨[0,0],rfl⟩) rfl
    rcases List.mem_cons.mp rest with rfl|last
    · rfl
    cases List.mem_singleton.mp last
    apply unary (site.down ⟨[0,2],rfl⟩) (by decide)
    exact detachedWalk (site.down ⟨[0,2,0],rfl⟩) (smaller given ⟨[0,2,0],rfl⟩) rfl
  · rename_i eq
    cases eq
    apply unary site (by decide)
    apply descend (site.down ⟨[0],rfl⟩) (by simp [Node.symbol])
    intro y mem
    rcases List.mem_cons.mp mem with rfl|rest
    · exact detachedWalk (site.down ⟨[0,0],rfl⟩) (smaller given ⟨[0,0],rfl⟩) rfl
    rcases List.mem_cons.mp rest with rfl|last
    · rfl
    cases List.mem_singleton.mp last
    apply unary (site.down ⟨[0,2],rfl⟩) (by decide)
    exact labels (site.down ⟨[0,2,0],rfl⟩) (smaller given ⟨[0,2,0],rfl⟩)
      (Bool.and_eq_true_iff.mp shape).2
  · contradiction
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

end Ecma262.Runtime.ExpressionCoverage.Total
