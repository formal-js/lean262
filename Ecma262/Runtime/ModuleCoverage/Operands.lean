module

public import Ecma262.Runtime.ModuleCoverage.Expressions
public import Ecma262.Runtime.ExpressionCoverage.Arrow.Module
public import Ecma262.Runtime.ExpressionCoverage.Functions.Module
public import Ecma262.Runtime.ExpressionCoverage.ObjectMethods.Module
public import Ecma262.Runtime.ExpressionCoverage.Classes.Methods
public import Ecma262.Runtime.ExpressionCoverage.Script.Definitions

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Operands
open Grammar SourceCode StrictMode AnnexC ScriptSyntax ExpressionCoverage
open Expressions (context)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
variable {r : Realm} {opts : Options} {src : Source} {n top x : Node}

abbrev covers := Script.covers

theorem at_site (test : covers n = true) (loc : Within n x) : Script.allowed x = true :=
  Script.at_site test loc

theorem aligned : (context r opts).cfg =
    {Entry.config .module (sourceFeatures r opts) with strict := (context r opts).cfg.strict} := rfl

def Supply (r : Realm) (opts : Options) (n : Node) :=
  ∀ x, Within n x → Solved (context r opts) x

theorem methods_at (ok : Accepted .module (sourceFeatures r opts) src n)
    (root : Within n top) (loc : Within top x) (test : covers top = true) (ih : Smaller (context r opts) x) :
    Classes.Methods.Ready (context r opts) x := by
  intro z below method
  have sub := loc.trans below.position
  have h := at_site test sub
  obtain ⟨_,seen⟩ := root.trans sub
  unfold Script.allowed at h
  rw [method.tag] at h
  exact FunctionLists.method_module method ok seen (AnnexC.inherited seen false) aligned
    (Directive.Supply.inherited (ctx := context r opts)
      (ParameterOperands.supply ok.parsed ⟨_,seen⟩ (fun _ b => ih _ (below.position.below b)) rfl)) h


theorem methods (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n x) (test : covers n = true) (ih : Smaller (context r opts) x) :
    Classes.Methods.Ready (context r opts) x :=
  methods_at ok ⟨[],rfl⟩ loc test ih

theorem supply_at (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n top) (test : covers top = true) : Supply r opts top := by
  intro x inner
  apply solved
  intro y pos ih
  have sub := inner.trans pos
  have site := loc.trans sub
  have ready := methods_at ok loc sub test ih
  refine components ih ?_ ?_ ?_
  · intro p
    exact Objects.typed p ⟨fun z pos => (ih z pos).get (by decide),
      fun z b method _ _ => ready z b method⟩
  · intro p
    exact Classes.Methods.of_methods p (CheckedTree.of_accepted ok) site ih ready
      (StaticSeries.Resources.blocks (ctx := context r opts) (CheckedTree.of_accepted ok) site rfl ih (Script.blocks test sub)
        (.inl p.tag) rfl)
  intro k m p
  have params := Directive.Supply.inherited (ctx := context r opts)
    (ParameterOperands.supply ok.parsed site ih rfl)
  obtain ⟨_,found⟩ := site
  have h := at_site test sub
  unfold Script.allowed at h
  rw [p.tag] at h
  simp only [functions,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> first
    | exact FunctionLists.arrow_module p (by decide) ok found (AnnexC.inherited found false) aligned params h
    | exact ExpressionCoverage.Functions.typed p (by decide)
        (ExpressionCoverage.Functions.ready_module ok found (AnnexC.inherited found false)
          aligned (FunctionLists.operands p params
            (FunctionLists.Nested.moduleSite ok found aligned) h))

theorem supply (ok : Accepted .module (sourceFeatures r opts) src n)
    (test : covers n = true) : Supply r opts n :=
  supply_at ok ⟨[],rfl⟩ test

end Ecma262.Runtime.ModuleCoverage.Operands
