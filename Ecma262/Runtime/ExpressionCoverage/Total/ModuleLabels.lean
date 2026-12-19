module

public import Ecma262.Runtime.ExpressionCoverage.Total.ModuleFunction

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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
open StrictMode LoopAudit

private theorem illegal (md : ctx.cfg.moduleGoal = true)
    (site : Site ctx (.production .LabelledItem ts ρ [.production .FunctionDeclaration us σ ys])) :
    False := by
  obtain ⟨_,_,_,_,ok,found,mode,same⟩ := site
  obtain ⟨q,good,_,_⟩ := Flow.validation_at ok found mode same (.self _)
  cases q <;> simp [accepted,validStatementNode,Node.symbol,StatementErrors.direct,Node.children,md] at good

theorem noChain {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
    (md : ctx.cfg.moduleGoal = true) (site : Site ctx (.production .Statement ts ρ xs))
    (shape : Nested.chain (.production .Statement ts ρ xs) = true) : False := by
  rw [Nested.chain.eq_def] at shape
  split at shape <;> subst_vars
  · rename_i eq
    cases eq
    exact illegal md (site.down ⟨[0,2],rfl⟩)
  · rename_i eq
    cases eq
    exact noChain md (site.down ⟨[0,2,0],rfl⟩) (Bool.and_eq_true_iff.mp shape).2
  · contradiction
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

theorem plain (md : ctx.cfg.moduleGoal = true) (site : Site ctx (.production .Statement ts ρ xs)) :
    isLabelledFunction (.production .Statement ts ρ xs) = false := by
  exact Bool.eq_false_iff.mpr fun yes => noChain md site (Hoist.chain site yes)

end Modules
end Ecma262.Runtime.ExpressionCoverage.Total
