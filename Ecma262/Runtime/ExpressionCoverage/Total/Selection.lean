module

public import Ecma262.Runtime.ExpressionCoverage.Total.Series
public import Ecma262.Runtime.ExpressionCoverage.Total.SwitchCases
public import Ecma262.Runtime.ExpressionCoverage.Total.SwitchTargets
public import Ecma262.Runtime.ExpressionCoverage.Total.Expand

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
open Flow.SwitchNested (All)
variable {l : Labels.Context}

def Cleared (ctx : Context) : Prop :=
  ∀ {ts ρ xs} {l : Labels.Context}, Site ctx (.production .Statement ts ρ xs) →
    Labels.inspect .nesting (.production .Statement ts ρ xs) l = false →
    isLabelledFunction (.production .Statement ts ρ xs) = false →
    All (fun y => Labels.inspect .nesting y {l with inSwitch := false} = false ∧ isLabelledFunction y = false)
      (Flow.SwitchNested.expand eligible true (.production .Statement ts ρ xs))

theorem selection (ready : Cleared ctx) (site : Site ctx (.production .Statement ts ρ
    [.production .BreakableStatement us σ [.production .SwitchStatement vs τ xs]]))
    (safe : Labels.inspect .nesting (.production .Statement ts ρ
      [.production .BreakableStatement us σ [.production .SwitchStatement vs τ xs]]) l = false)
    (ih : Shorter (.production .Statement ts ρ
      [.production .BreakableStatement us σ [.production .SwitchStatement vs τ xs]])) :
    traverses l (.production .Statement ts ρ
      [.production .BreakableStatement us σ [.production .SwitchStatement vs τ xs]]) = true := by
  let x := Node.production .Statement ts ρ [.production .BreakableStatement us σ [.production .SwitchStatement vs τ xs]]
  let ok := fun y => Labels.inspect .nesting y {l with inSwitch := false} = false ∧ isLabelledFunction y = false
  have each : ∀ y ∈ Flow.Switch.branches x, All ok (Flow.SwitchNested.expand eligible true y) := by
    intro y mem
    obtain ⟨a,b⟩ := switchTarget safe mem
    have pos := Flow.Switch.below mem
    obtain ⟨_,_,_,rfl⟩ := Flow.Switch.production mem
    exact ready (l := {l with inSwitch := true}) (site.down pos.position) a b
  have all : All ok (Flow.SwitchNested.combined eligible true x) := by
    constructor
    · apply List.all_eq_true.mpr
      intro q mem
      obtain ⟨y,m,rfl⟩ := List.mem_map.mp mem
      exact (each y m).1
    · intro y mem
      obtain ⟨q,inList,member⟩ := List.mem_flatMap.mp mem
      obtain ⟨u,m,rfl⟩ := List.mem_map.mp inList
      exact (each u m).2 y member
  rw [traverses,Flow.treeUsing]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨switchCases site,all.1⟩,List.all_eq_true.mpr ?_⟩
  rintro ⟨y,m⟩ _
  obtain ⟨b,_,_,_,rfl⟩ := Flow.SwitchNested.locate m
  obtain ⟨safe,plain⟩ := all.2 _ m
  exact ih (q := {l with inSwitch := false}) b safe rfl plain

end Ecma262.Runtime.ExpressionCoverage.Total
