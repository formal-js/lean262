module

public import Ecma262.Runtime.ExpressionCoverage.Total.Site

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar FunctionLists
open Nested (Site)
open StatementAudit.Bindings (Retained)

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {ctx : Context} {k : NT} {l : Labels.Context} {c : Config}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node}

/-- The unlabelled break alternative can rely on iteration nesting only
when the switch case has been handled separately. The two labelled
alternatives are recognized by the extended statement grammar. -/
private theorem jump (gen : Retained c k (.production k us σ xs))
    (kind : k = .ContinueStatement ∨ k = .BreakStatement)
    (safe : Labels.inspect .nesting (.production .Statement ts ρ [.production k us σ xs]) l = false)
    (off : l.inSwitch = false) :
    Flow.treeUsing Nested.eligible true l.inIteration
      (.production .Statement ts ρ [.production k us σ xs]) = true := by
  rcases kind with rfl|rfl
  all_goals
    obtain ⟨atoms,mem,fit⟩ := row gen rfl (by decide)
    change atoms ∈ [_,_] at mem
    rcases List.mem_cons.mp mem with rfl|more
    · cases fit with
      | word _ rest =>
        cases rest with
        | word _ last =>
          cases last
          simp only [Flow.treeUsing.eq_def,Jumps.arm.eq_def]
          change l.inIteration = true
          cases iter : l.inIteration
          · cases l with
            | mk names loops it sw =>
              change it = false at iter
              change sw = false at off
              subst it sw
              contradiction
          · rfl
    · cases List.mem_singleton.mp more
      cases fit with
      | word _ rest =>
        cases rest with
        | call _ rest =>
          cases rest with
          | word _ last =>
            cases last
            simp only [Flow.treeUsing.eq_def]; rfl

local macro "finishLeaf" : tactic =>
  `(tactic| (simp only [Flow.treeUsing.eq_def,Jumps.arm.eq_def,Conditions.arm.eq_def]; rfl))

/-- Recover the generated statement rows, including the optional operand
of return, rather than assuming that their retained children fit the test. -/
theorem leaf
    (site : Site ctx (.production .Statement ts ρ [.production k us σ xs]))
    (kind : k ∈ [NT.VariableStatement,.EmptyStatement,.ExpressionStatement,.ContinueStatement,
      .BreakStatement,.ReturnStatement,.ThrowStatement,.DebuggerStatement])
    (safe : Labels.inspect .nesting (.production .Statement ts ρ [.production k us σ xs]) l = false)
    (off : l.inSwitch = false) :
    Flow.treeUsing Nested.eligible true l.inIteration
      (.production .Statement ts ρ [.production k us σ xs]) = true := by
  obtain ⟨_,gen⟩ := generated (site.down
    (y := .production k us σ xs) ⟨[0],rfl⟩)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Flow.treeUsing]
  · obtain ⟨_,m,h⟩ := row gen rfl (by decide)
    cases List.mem_singleton.mp m
    cases h with
    | word _ rest => cases rest; finishLeaf
  · obtain ⟨_,m,h⟩ := row gen rfl (by decide)
    cases List.mem_singleton.mp m
    cases h with
    | call _ rest =>
      cases rest with
      | word _ last => cases last; finishLeaf
  · exact jump gen (.inl rfl) safe off
  · exact jump gen (.inr rfl) safe off
  · obtain ⟨atoms,m,h⟩ := row gen rfl (by decide)
    change atoms ∈ [_,_] at m
    rcases List.mem_cons.mp m with rfl|more
    · cases h with
      | word _ rest =>
        cases rest with
        | word _ last => cases last; finishLeaf
    · cases List.mem_singleton.mp more
      cases h with
      | word _ rest =>
        cases rest with
        | call _ rest =>
          cases rest with
          | word _ last => cases last; finishLeaf
  · obtain ⟨_,m,h⟩ := row gen rfl (by decide)
    cases List.mem_singleton.mp m
    cases h with
    | word _ rest =>
      cases rest with
      | call _ rest =>
        cases rest with
        | word _ last => cases last; finishLeaf
  · obtain ⟨_,m,h⟩ := row gen rfl (by decide)
    cases List.mem_singleton.mp m
    cases h with
    | word _ rest =>
      cases rest with
      | word _ last => cases last; finishLeaf

end Ecma262.Runtime.ExpressionCoverage.Total
