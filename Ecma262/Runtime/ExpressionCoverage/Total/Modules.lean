module

public import Ecma262.Runtime.ExpressionCoverage.Total.ModuleItems

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y root : Node} {ctx : Context}
  {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node}
namespace Modules
open Nested (Site)
open SourceCode ExportAudit
variable {r : Realm} {opts : Options} {src : Source}

theorem item {a : Article} (md : ctx.cfg.moduleGoal = true) (site : Site ctx x)
    (safe : Labels.inspect .nesting x {} = false) (art : Item x a) :
    ModuleCoverage.Fragment.item a.node = true := by
  cases art with
  | ordinary => exact ordinary md (site.down ⟨[0],rfl⟩) (Bool.or_eq_false_iff.mp safe).1
  | imported => exact other rfl
  | exported dec => exact exported (site.down ⟨[0],rfl⟩) dec

theorem articles {as : List Article} (md : ctx.cfg.moduleGoal = true) (site : Site ctx x)
    (safe : Labels.inspect .nesting x {} = false) (arts : Articles x as) :
    (as.map Article.node).all ModuleCoverage.Fragment.item = true := by
  induction arts with
  | first a =>
    rw [List.map_singleton,List.all_cons,List.all_nil,Bool.and_true]
    exact item md (site.down ⟨[0],rfl⟩) (Bool.or_eq_false_iff.mp safe).1 a
  | more _ a ih =>
    obtain ⟨left,right⟩ := Bool.or_eq_false_iff.mp safe
    rw [List.map_append,List.all_append,List.map_singleton,List.all_cons,List.all_nil,Bool.and_true]
    exact Bool.and_eq_true_iff.mpr ⟨ih (site.down ⟨[0],rfl⟩) left,
      item md (site.down ⟨[1],rfl⟩) (Bool.or_eq_false_iff.mp right).1 a⟩

theorem covers (ok : Accepted .module (sourceFeatures r opts) src x) :
    ModuleCoverage.Fragment.covers x = true := by
  have site : Site (ModuleCoverage.Expressions.context r opts) x :=
    Nested.moduleSite (path := []) ok rfl ModuleCoverage.Operands.aligned
  refine Bool.and_eq_true_iff.mpr ⟨expressionCoverage site,?_⟩
  obtain ⟨as,doc⟩ := module_text ok.parsed
  have safe := noJump (ModuleCoverage.labels ok doc)
  rw [doc.items]
  cases doc with
  | empty => rfl
  | body arts =>
    exact articles rfl (site.down ⟨[0,0],rfl⟩)
      (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp safe).1).1 arts

theorem translated (ok : Accepted .module (sourceFeatures r opts) src x) :
    ∃ code, ModuleBody.compile r x opts = .ok code :=
  ModuleCoverage.Fragment.translated ok (covers ok)

theorem stored {h : Heap} {id : ModuleId}
    (ok : Accepted .module (sourceFeatures r opts) src x)
    (free : h.modules id = none) (δ : Dispatch) (host : Option Nat) :
    ∃ code final, ModuleCoverage.Expressions.Stored δ r opts src x h final id host code := by
  obtain ⟨as,doc⟩ := module_text ok.parsed
  obtain ⟨bs,code,good⟩ := ModuleCoverage.ordered (ModuleCoverage.Fragment.support ok (covers ok) _ doc)
  obtain ⟨_,final,saved⟩ := ModuleCoverage.Expressions.install ok doc code good free δ host
  exact ⟨_,final,saved⟩

end Modules
end Ecma262.Runtime.ExpressionCoverage.Total
