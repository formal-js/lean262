module

public import Ecma262.Runtime.ExpressionCoverage.Total.Coverage

@[expose] public section

namespace Ecma262.Runtime.EvalCoverage
open Grammar SourceCode StrictMode AnnexC ScriptSyntax
open ExpressionCoverage ExpressionCoverage.FunctionLists
open ExpressionCoverage.FunctionLists.Nested (Site)
open LegacyAudit (Pass)
open StatementAudit.Hoistable (operands)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : ExpressionCoverage.Context} {x y n : Node} {k : NT} {src : Source}
  {d : Option EvalContext} {r : Realm} {opts : Options} {path : List Nat}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node}

theorem bodyScope (site : Site ctx x) (pass : body Nested.accepts x = true) :
    checkScope x = .ok () := by
  obtain ⟨_,_,_,_,ok,found,_⟩ := site
  exact body_scope_at ok ⟨_,found⟩ pass

theorem function (site : Site ctx x) (p : Input ctx k x) (s : Directive.Supply ctx x)
    (m : k ∈ Functions.kinds) (yes : expression x = true) : Typed ctx x := by
  apply Functions.typed p m
  intro f eq good
  subst x
  have tags : ∀ j ∈ Functions.kinds, some j ≠ some NT.FunctionBody ∧ some j ≠ some NT.ClassTail := by decide
  have checked := site.checked (by rw [p.tag]; exact (tags k m).1) (by rw [p.tag]; exact (tags k m).2)
  have test := (expression_iff f).mp yes
  have loc : Within f.node f.body := (child (FunctionBody.Expression.member f)).position
  have scope := bodyScope (site.down loc) test
  have labels : validLabelsFor (f.inner ctx.cfg) f.body = true := by
    cases on : hasUseStrictDirective f.body with
    | false =>
      rw [show f.inner ctx.cfg = ctx.cfg by simp [Functions.Form.inner,on]]
      exact body_labels (site.down loc).cert test
    | true =>
      rw [Directive.function_inner f on ctx]
      exact body_labels (site.enter (Directive.function_enters on).2).cert test
  have stat : Functions.Static ctx f := ⟨checked,scope,labels⟩
  refine ⟨stat,fun path => ?_⟩
  obtain ⟨args,program,code,names,vars,brk,cont⟩ :=
    FunctionLists.operands p s site yes f rfl good stat path
  refine ⟨program,?_,code,names,vars,brk,cont⟩
  cases on : hasUseStrictDirective f.body with
  | false =>
    rw [show f.inner ctx.cfg = ctx.cfg by simp [Functions.Form.inner,on]] at args ⊢
    exact (site.down ⟨_,Functions.param_occurrence f⟩).parameters good.1 (by decide)
      (Functions.parameter_names stat) args
  | true =>
    rw [Directive.function_inner f on ctx] at args ⊢
    exact (site.enter (Directive.function_enters on).1).parameters good.1 (by decide)
      (Functions.parameter_names stat) args

end Ecma262.Runtime.EvalCoverage
