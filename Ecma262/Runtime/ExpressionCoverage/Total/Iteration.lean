module

public import Ecma262.Runtime.ExpressionCoverage.Total.Classic
public import Ecma262.Runtime.ExpressionCoverage.Total.ForInOf
public import Ecma262.Runtime.ExpressionCoverage.Total.HoistLabels

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar FunctionLists
open Nested (Site)
open StatementErrors (direct checkIteration)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : Context} {x : Node} {k : NT} {l : Labels.Context}
  {ts us vs ws : Grammar.Stream} {ρ σ τ υ : Env} {xs ys : List Node}

namespace Loops

/-- The enclosing IterationStatement sets the iteration flag before the
body is visited. Conditions, initializers and updates are expressions. -/
private def Bodies (xs : List Node) (q : Labels.Context) : Prop :=
  ∀ {a α zs}, Node.production .Statement a α zs ∈ xs →
    Labels.inspect .nesting (.production .Statement a α zs) q = false →
    isLabelledFunction (.production .Statement a α zs) = false →
    Flow.treeUsing Nested.eligible true true (.production .Statement a α zs) = true

private theorem whileBody (site : Site ctx (.production k ws υ ys))
    (kind : k = .WhileStatement ∨ k = .DoWhileStatement)
    (safe : Labels.inspect .nesting (.production k ws υ ys) l = false)
    (mem : x ∈ ys)
    (body : StatementErrors.direct (.production k ws υ ys) .Statement = some x)
    (no : StatementErrors.direct (.production k ws υ ys) .Initializer = none) :
    Labels.inspect .nesting x l = false ∧ isLabelledFunction x = false := by
  constructor
  · rcases kind with rfl|rfl <;>
      change (Node.foldChildren _ ys).any (fun f : Labels.Context → Bool => f l) = false at safe
    all_goals
      rw [Supplemental.fold_children,List.any_map] at safe
      exact Bool.eq_false_iff.mpr (List.any_eq_false.mp safe _ mem)
  · obtain ⟨_,_,_,_,ok,found,mode,same⟩ := site
    obtain ⟨_,pass,_,_⟩ := Flow.validation_at ok found mode same (.self _)
    cases bad : isLabelledFunction x
    · rfl
    rcases kind with rfl|rfl <;>
      simp only [LoopAudit.accepted,validStatementNode,Node.symbol,checkIteration,body,no,
        Option.isSome_none,Bool.false_eq_true,ite_false,bad,ite_true] at pass <;> contradiction

private theorem pre (site : Site ctx (.production .WhileStatement ws υ ys))
    (safe : Labels.inspect .nesting (.production .WhileStatement ws υ ys) l = false)
    (ih : Bodies ys l) (inside : Bool) :
    Flow.treeUsing Nested.eligible true inside (.production .Statement ts ρ
      [.production .BreakableStatement us σ [.production .IterationStatement vs τ
        [.production .WhileStatement ws υ ys]]]) = true := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  cases List.mem_singleton.mp m
  repeat' rcases h with _ | ⟨_,h⟩ | ⟨h⟩ | ⟨_,h⟩
  rw [Flow.treeUsing]
  have ok := whileBody site (.inl rfl) safe
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) rfl rfl
  exact ih (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ok.1 ok.2

private theorem post (site : Site ctx (.production .DoWhileStatement ws υ ys))
    (safe : Labels.inspect .nesting (.production .DoWhileStatement ws υ ys) l = false)
    (ih : Bodies ys l) (inside : Bool) :
    Flow.treeUsing Nested.eligible true inside (.production .Statement ts ρ
      [.production .BreakableStatement us σ [.production .IterationStatement vs τ
        [.production .DoWhileStatement ws υ ys]]]) = true := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  cases List.mem_singleton.mp m
  repeat' rcases h with _ | ⟨_,h⟩ | ⟨h⟩ | ⟨_,h⟩
  rw [Flow.treeUsing]
  have ok := whileBody site (.inr rfl) safe (.tail _ (.head _)) rfl rfl
  exact ih (.tail _ (.head _)) ok.1 ok.2

private theorem classicLoop (site : Site ctx (.production .ForStatement ws υ ys))
    (safe : Labels.inspect .nesting (.production .ForStatement ws υ ys) l = false)
    (ih : Bodies ys l) (inside : Bool) :
    Flow.treeUsing Nested.eligible true inside (.production .Statement ts ρ
      [.production .BreakableStatement us σ [.production .IterationStatement vs τ
        [.production .ForStatement ws υ ys]]]) = true := by
  rw [Flow.treeUsing]
  have pass := classic site
  refine Bool.and_eq_true_iff.mpr ⟨pass,List.all_eq_true.mpr ?_⟩
  rintro ⟨y,mem⟩ _
  apply Bool.or_eq_true_iff.mpr
  by_cases body : y.symbol = some .Statement
  · right
    have allowed := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).1 _ mem
    cases y with
    | terminal | token => contradiction
    | production =>
      cases body
      obtain ⟨plain,good⟩ := classic_child site safe mem
      exact ih mem good plain
  · left; exact bne_iff_ne.mpr body

/-- Assignment-pattern refinements retain the left-hand-side slot.
Neither the ordinary nor the initialized row has any token slots. -/
private theorem enumerationBody (site : Site ctx (.production .ForInOfStatement ws υ ys))
    (mem : x ∈ ys) (tag : x.symbol = some .Statement) :
    ∃ a α zs, x = .production .Statement a α zs := by
  cases x with
  | terminal => contradiction
  | production => cases tag; exact ⟨_,_,_,rfl⟩
  | token =>
    rcases Bool.or_eq_true_iff.mp (forInOf site) with regular|legacy
    · obtain ⟨_,_,all⟩ := Flow.ForInOf.accepted_child regular
      have ok := all _ mem
      contradiction
    · have slot := List.mem_map_of_mem (f := StatementAudit.ForLoops.position) mem
      rw [Flow.ForInOf.Annex.shape legacy] at slot
      obtain ⟨_,_,eq⟩ := List.mem_map.mp slot
      contradiction

private theorem enumeration (site : Site ctx (.production .ForInOfStatement ws υ ys))
    (safe : Labels.inspect .nesting (.production .ForInOfStatement ws υ ys) l = false)
    (ih : Bodies ys l) (inside : Bool) :
    Flow.treeUsing Nested.eligible true inside (.production .Statement ts ρ
      [.production .BreakableStatement us σ [.production .IterationStatement vs τ
        [.production .ForInOfStatement ws υ ys]]]) = true := by
  rw [Flow.treeUsing]
  simp only [Bool.true_and]
  refine Bool.and_eq_true_iff.mpr ⟨forInOf site,List.all_eq_true.mpr ?_⟩
  rintro ⟨y,mem⟩ _
  apply Bool.or_eq_true_iff.mpr
  by_cases body : y.symbol = some .Statement
  · obtain ⟨a,α,zs,rfl⟩ := enumerationBody site mem body
    cases labelled : isLabelledFunction (.production .Statement a α zs)
    · exact .inl (Bool.or_eq_true_iff.mpr (.inr (ih mem (forInOf_nesting mem safe) labelled)))
    · have legacy := (forInOf_body site mem).resolve_left (by rw [labelled];decide)
      right
      exact Bool.and_eq_true_iff.mpr ⟨legacy,Hoist.chain (site.down (child mem).position) labelled⟩
  · exact .inl (Bool.or_eq_true_iff.mpr (.inl (bne_iff_ne.mpr body)))

private theorem childSafe (safe : Labels.inspect .nesting (.production .Statement ts ρ
    [.production .BreakableStatement us σ [.production .IterationStatement vs τ [x]]]) l = false) :
    Labels.inspect .nesting x {l with inIteration := true} = false := by
  change (((Labels.inspect .nesting x {l with inIteration := true} || false) || false) || false) = false at safe
  simpa only [Bool.or_false] using safe

end Loops

/-- All four retained iteration productions. Recurse only on the
statement body, in the label context set by IterationStatement. The
Annex B initialized for-in alternative also admits labelled functions. -/
theorem iteration
    (site : Site ctx (.production .Statement ts ρ [.production .BreakableStatement us σ
      [.production .IterationStatement vs τ xs]]))
    (safe : Labels.inspect .nesting (.production .Statement ts ρ [.production .BreakableStatement us σ
      [.production .IterationStatement vs τ xs]]) l = false)
    (off : l.inSwitch = false)
    (ih : ∀ {a α zs} {q : Labels.Context},
      Below (.production .Statement ts ρ [.production .BreakableStatement us σ
        [.production .IterationStatement vs τ xs]]) (.production .Statement a α zs) →
      Labels.inspect .nesting (.production .Statement a α zs) q = false →
      q.inSwitch = false → isLabelledFunction (.production .Statement a α zs) = false →
      Flow.treeUsing Nested.eligible true q.inIteration (.production .Statement a α zs) = true) :
    Flow.treeUsing Nested.eligible true l.inIteration (.production .Statement ts ρ
      [.production .BreakableStatement us σ [.production .IterationStatement vs τ xs]]) = true := by
  have pos : Within (.production .Statement ts ρ [.production .BreakableStatement us σ
      [.production .IterationStatement vs τ xs]]) (.production .IterationStatement vs τ xs) :=
    ⟨[0,0],rfl⟩
  obtain ⟨_,p⟩ := generated (site.down pos)
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  all_goals
    cases h with
    | call _ rest =>
      cases rest
      have loc := (pos.child (.head _)).position
      have inner := site.down loc
      have jump := Loops.childSafe safe
      first
        | refine Loops.post inner jump ?_ _
        | refine Loops.pre inner jump ?_ _
        | refine Loops.classicLoop inner jump ?_ _
        | refine Loops.enumeration inner jump ?_ _
      intro _ _ _ mem good
      exact ih (loc.child mem) good off

end Ecma262.Runtime.ExpressionCoverage.Total
