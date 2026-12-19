module

public import Ecma262.Runtime.ExpressionCoverage.Total.HoistClass
public import Ecma262.Runtime.ExpressionCoverage.Total.HoistLabels
public import Ecma262.Runtime.ExpressionCoverage.Total.Lexical

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar FunctionLists
open Nested (Site)
open Flow
open StatementErrors (containsUsing)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : Context} {k : NT} {x : Node}
  {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys : List Node}

namespace Cases

/-- A direct bare break is closed here. Ordinary statements, including
conditionals, are handed to the nested switch traversal. -/
private theorem command (no : isLabelledFunction (.production .Statement ts ρ xs) = false) :
    Switch.command (.production .Statement ts ρ xs) = true := by
  rw [Switch.command.eq_def]
  split
  · rfl
  · rename_i apart h
    cases h
    simp only [no,Bool.not_false,Bool.and_true]
    rw [Switch.forward.eq_def]
    split <;> first | rfl | contradiction | exact False.elim (apart _ _ _ _ rfl)
  · rename_i h
    exact False.elim (h _ _ _ rfl)

private theorem statement (site : Site ctx (.production .StatementListItem ts ρ
    [.production .Statement us σ ys])) :
    Switch.item Nested.eligible (.production .StatementListItem ts ρ
      [.production .Statement us σ ys]) = true := by
  rw [Switch.item]
  apply Bool.or_eq_true_iff.mpr
  cases h : isLabelledFunction (.production .Statement us σ ys)
  · exact .inl (command h)
  · right
    simp [Nested.eligible,Node.symbol,Nested.special,Hoist.labelled site h]

private theorem declaration (site : Site ctx (.production .StatementListItem ts ρ
    [.production .Declaration us σ ys]))
    (no : containsUsing (.production .StatementListItem ts ρ [.production .Declaration us σ ys]) = false) :
    Switch.item Nested.eligible (.production .StatementListItem ts ρ
      [.production .Declaration us σ ys]) = true := by
  rw [Switch.item,no,Bool.not_false,Bool.and_true]
  obtain ⟨_,p⟩ := generated (site.down ⟨[0],rfl⟩)
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  all_goals
    cases h with
    | call _ rest =>
      cases rest
      apply Bool.or_eq_true_iff.mpr
      first
        | exact .inl (lexical_plain no)
        | exact .inr (Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl (Hoist.declaration site)))))
        | exact .inr (Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr (Hoist.localClass site)))))

private theorem item (site : Site ctx (.production .StatementListItem ts ρ xs))
    (no : containsUsing (.production .StatementListItem ts ρ xs) = false) :
    Switch.item Nested.eligible (.production .StatementListItem ts ρ xs) = true := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with | call _ rest => cases rest;exact statement site
  · cases h with | call _ rest => cases rest;exact declaration site no

private theorem rows {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
    (site : Site ctx (.production .StatementList ts ρ xs))
    (no : containsUsing (.production .StatementList ts ρ xs) = false) :
    Switch.rows Nested.eligible (.production .StatementList ts ρ xs) = true := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with | call _ rest =>
    cases rest
    rw [Switch.rows]
    exact item (site.down ⟨[0],rfl⟩) (Bool.or_eq_false_iff.mp no).1
  · cases h with | call _ rest =>
    cases rest with | call _ last =>
    cases last
    rw [Switch.rows]
    obtain ⟨first,other⟩ := Bool.or_eq_false_iff.mp no
    exact Bool.and_eq_true_iff.mpr ⟨rows (site.down ⟨[0],rfl⟩) first,
      item (site.down ⟨[1],rfl⟩) (Bool.or_eq_false_iff.mp other).1⟩
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

/-- The early error is local to the list immediately under this
clause. A resource declaration in a nested block remains possible. -/
private theorem clear (site : Site ctx (.production k ts ρ xs))
    (kind : k = .CaseClause ∨ k = .DefaultClause)
    (direct : StatementErrors.direct (.production k ts ρ xs) .StatementList = some x) :
    containsUsing x = false := by
  obtain ⟨_,_,_,_,ok,found,mode,same⟩ := site
  obtain ⟨_,pass,_,_⟩ := Flow.validation_at ok found mode same (.self _)
  rcases kind with rfl|rfl <;>
    simp only [LoopAudit.accepted,validStatementNode,Node.symbol,direct,Option.any_some] at pass
  all_goals
    split at pass
    · contradiction
    · exact Bool.eq_false_iff.mpr (by assumption)

private theorem clause (site : Site ctx (.production .CaseClause ts ρ xs)) :
    Switch.caseTest Nested.eligible (.production .CaseClause ts ρ xs) = true := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  all_goals
    repeat' rcases h with _ | ⟨_,h⟩ | ⟨h⟩ | ⟨_,h⟩
    first | rfl | exact rows (site.down ⟨[3],rfl⟩) (clear site (.inl rfl) rfl)

private theorem fallback (site : Site ctx (.production .DefaultClause ts ρ xs)) :
    Switch.defaultTest Nested.eligible (.production .DefaultClause ts ρ xs) = true := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  all_goals
    repeat' rcases h with _ | ⟨_,h⟩ | ⟨h⟩ | ⟨_,h⟩
    first | rfl | exact rows (site.down ⟨[2],rfl⟩) (clear site (.inr rfl) rfl)

private theorem clauses {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
    (site : Site ctx (.production .CaseClauses ts ρ xs)) :
    Switch.clausesTest Nested.eligible (.production .CaseClauses ts ρ xs) = true := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with | call _ rest =>
    cases rest
    rw [Switch.clausesTest]
    exact clause (site.down ⟨[0],rfl⟩)
  · cases h with | call _ rest =>
    cases rest with | call _ last =>
    cases last
    rw [Switch.clausesTest]
    exact Bool.and_eq_true_iff.mpr ⟨clauses (site.down ⟨[0],rfl⟩),clause (site.down ⟨[1],rfl⟩)⟩
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

theorem block (site : Site ctx (.production .CaseBlock ts ρ xs)) :
    Switch.blockTest Nested.eligible (.production .CaseBlock ts ρ xs) = true := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_,_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    repeat' rcases h with _ | ⟨_,h⟩ | ⟨h⟩ | ⟨_,h⟩
    simp only [Switch.blockTest,Bool.and_eq_true]
  · exact clauses (site.down ⟨[1],rfl⟩)
  · exact fallback (site.down ⟨[1],rfl⟩)
  · exact ⟨fallback (site.down ⟨[1],rfl⟩),clauses (site.down ⟨[2],rfl⟩)⟩
  · exact ⟨clauses (site.down ⟨[1],rfl⟩),fallback (site.down ⟨[2],rfl⟩)⟩
  · exact ⟨⟨clauses (site.down ⟨[1],rfl⟩),fallback (site.down ⟨[2],rfl⟩)⟩,
      clauses (site.down ⟨[3],rfl⟩)⟩

end Cases

/-- The switch-case test follows from the retained syntactic rows and
their statement checks. Nested branches are tested independently. -/
theorem switchCases (site : Site ctx (.production .Statement ts ρ
    [.production .BreakableStatement us σ [.production .SwitchStatement vs τ xs]])) :
    Switch.test Nested.eligible true (.production .Statement ts ρ
      [.production .BreakableStatement us σ [.production .SwitchStatement vs τ xs]]) = true := by
  obtain ⟨_,p⟩ := generated (site.down ⟨[0,0],rfl⟩)
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  cases List.mem_singleton.mp m
  repeat' rcases h with _ | ⟨_,h⟩ | ⟨h⟩ | ⟨_,h⟩
  simp only [Switch.test,Bool.or_true,Bool.true_and]
  exact Cases.block (site.down ⟨[0,0,4],rfl⟩)

end Ecma262.Runtime.ExpressionCoverage.Total
