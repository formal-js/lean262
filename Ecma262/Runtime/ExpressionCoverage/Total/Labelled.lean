module

public import Ecma262.Runtime.ExpressionCoverage.Total.Site

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar FunctionLists
open Nested (Site)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {ts us vs ws it sep kw lp rp : Grammar.Stream}
  {ρ σ τ υ φ : Env} {xs ys zs : List Node} {l : Labels.Context}

/-- Reading the label succeeds before inspecting the nested statement.
The label is added to the active list, preserving both nesting flags. -/
private theorem underLabel
    (safe : Labels.inspect .nesting (.production .Statement ts ρ [.production .LabelledStatement us σ
      [.production .LabelIdentifier vs τ ys,.terminal sep,
       .production .LabelledItem ws υ [.production .Statement it φ zs]]]) l = false) :
    ∃ name, identifierStringValue (.production .LabelIdentifier vs τ ys) = some name ∧
      Labels.inspect .nesting (.production .Statement it φ zs)
        {l with labels := l.labels ++ [name]} = false := by
  have sub := (Bool.or_eq_false_iff.mp safe).1
  change (match identifierStringValue (.production .LabelIdentifier vs τ ys) with
    | some name => (((Labels.inspect .nesting (.production .Statement it φ zs)
        {l with labels := l.labels ++ [name]} || false) || false))
    | _ => true) = false at sub
  cases eq : identifierStringValue (.production .LabelIdentifier vs τ ys) with
  | none => rw [eq] at sub; contradiction
  | some name => exact ⟨name,rfl,by simpa only [eq,Bool.or_false] using sub⟩

/-- For a chain that is not a labelled function, the grammar can only
select the Statement alternative at the next LabelledItem. -/
theorem labelled
    (site : Site ctx (.production .Statement ts ρ [.production .LabelledStatement us σ xs]))
    (safe : Labels.inspect .nesting (.production .Statement ts ρ [.production .LabelledStatement us σ xs]) l = false)
    (off : l.inSwitch = false)
    (plain : isLabelledFunction (.production .Statement ts ρ [.production .LabelledStatement us σ xs]) = false)
    (ih : ∀ {a α zs} {q : Labels.Context},
      Below (.production .Statement ts ρ [.production .LabelledStatement us σ xs]) (.production .Statement a α zs) →
      Labels.inspect .nesting (.production .Statement a α zs) q = false →
      q.inSwitch = false → isLabelledFunction (.production .Statement a α zs) = false →
      Flow.treeUsing Nested.eligible true q.inIteration (.production .Statement a α zs) = true) :
    Flow.treeUsing Nested.eligible true l.inIteration
      (.production .Statement ts ρ [.production .LabelledStatement us σ xs]) = true := by
  obtain ⟨_,p⟩ := generated (site.down (y := .production .LabelledStatement us σ xs) ⟨[0],rfl⟩)
  obtain ⟨_,m,h⟩ := row p rfl (by decide)
  cases List.mem_singleton.mp m
  cases h with | call _ rest =>
  cases rest with | word colon rest =>
  cases rest with | call item last =>
  cases last
  obtain ⟨r,m,child⟩ := row item rfl (by decide)
  change r ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases child with | call _ last =>
    cases last
    obtain ⟨name,_,sub⟩ := underLabel safe
    change (((isLabelledFunction _ || false) || false) || false) = false at plain
    simp only [Bool.or_false] at plain
    rw [Flow.treeUsing]
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,beq_iff_eq.mpr colon⟩,?_⟩
    exact ih (q := {l with labels := l.labels ++ [name]}) ⟨⟨[0,2,0],rfl⟩,by simp; omega⟩ sub off plain
  · cases child with | call _ last =>
    cases last
    contradiction

private theorem withPlain
    (pass : LoopAudit.accepted ctx.realm ctx.opts ctx.cfg (.production .WithStatement us σ
      [.terminal kw,.terminal lp,.production .Expression vs τ ys,.terminal rp,
        .production .Statement it φ zs]) = .ok ()) :
    isLabelledFunction (.production .Statement it φ zs) = false := by
  have direct : StatementErrors.direct (.production .WithStatement us σ
      [.terminal kw,.terminal lp,.production .Expression vs τ ys,.terminal rp,
        .production .Statement it φ zs]) .Statement = some (.production .Statement it φ zs) := rfl
  apply Bool.eq_false_iff.mpr
  intro bad
  simp [LoopAudit.accepted,validStatementNode,Node.symbol,direct,bad] at pass

/-- WithStatement has no independent jump target. The prohibition on
labelled function bodies follows from validation at this source site. -/
theorem withStatement
    (site : Site ctx (.production .Statement ts ρ [.production .WithStatement us σ xs]))
    (safe : Labels.inspect .nesting (.production .Statement ts ρ [.production .WithStatement us σ xs]) l = false)
    (off : l.inSwitch = false)
    (_plain : isLabelledFunction (.production .Statement ts ρ [.production .WithStatement us σ xs]) = false)
    (ih : ∀ {a α zs} {q : Labels.Context},
      Below (.production .Statement ts ρ [.production .WithStatement us σ xs]) (.production .Statement a α zs) →
      Labels.inspect .nesting (.production .Statement a α zs) q = false →
      q.inSwitch = false → isLabelledFunction (.production .Statement a α zs) = false →
      Flow.treeUsing Nested.eligible true q.inIteration (.production .Statement a α zs) = true) :
    Flow.treeUsing Nested.eligible true l.inIteration
      (.production .Statement ts ρ [.production .WithStatement us σ xs]) = true := by
  have loc : Within (.production .Statement ts ρ [.production .WithStatement us σ xs])
      (.production .WithStatement us σ xs) := ⟨[0],rfl⟩
  obtain ⟨_,p⟩ := generated (site.down loc)
  have pass := site.cert.withBody loc
  obtain ⟨_,m,h⟩ := row p rfl (by decide)
  cases List.mem_singleton.mp m
  cases h with | word _ rest =>
  cases rest with | word _ rest =>
  cases rest with | call _ rest =>
  cases rest with | word _ rest =>
  cases rest with | call stmt last =>
  cases last
  change ((Labels.inspect .nesting _ l || false) || false) = false at safe
  simp only [Bool.or_false] at safe
  rw [Flow.treeUsing]
  exact Bool.and_eq_true_iff.mpr ⟨rfl,ih
    (loc.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) safe off (withPlain pass)⟩

end Ecma262.Runtime.ExpressionCoverage.Total
