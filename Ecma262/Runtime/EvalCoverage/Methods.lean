module

public import Ecma262.Runtime.EvalCoverage.Functions

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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
open MethodDefinitionAudit

private theorem methodInputs {nt : NT} {f : ParameterAudit.Frame}
    (site : Site ctx (f.node nt)) (layout : ParameterAudit.Layout nt f)
    (tag : nt = .UniqueFormalParameters ∨ nt = .PropertySetParameterList)
    (bound : Pass (boundNames (f.node nt)))
    (more : StatementAudit.Hoistable.operands ctx.realm ctx.opts ctx.cfg path (f.node nt)) :
    ParameterAudit.inputs ctx.realm ctx.opts ctx.cfg path (f.node nt) := by
  rcases tag with rfl|rfl
  · cases layout with
    | unique params =>
      exact ⟨(site.down ⟨[0],rfl⟩).parameters params (by decide) bound more.1,trivial⟩
  · cases layout with
    | setter item =>
      exact ⟨(site.down ⟨[0],rfl⟩).parameters item (by decide) bound more.1,trivial⟩

theorem method (site : Site ctx x) (p : Input ctx .MethodDefinition x)
    (s : Directive.Supply ctx x) (yes : methodBody x = true) : Objects.Method ctx x := by
  have c : ObjectMethods.Children ctx x := by
    have auth := site
    obtain ⟨_,_,_,_,ok,found,_⟩ := site
    exact methods p s ok ⟨_,found⟩ auth yes
  intro j core parts defn ops path
  have loc := ObjectMethods.core_position (.self _) defn
  have pass := (site.down loc).checked (by cases defn.layout <;> simp [Node.symbol]) (by cases defn.layout <;> simp [Node.symbol])
  refine c.code _ _ _ defn ops path pass ?_
  by_cases g : j = .getter
  · subst j
    cases defn.layout
    trivial
  have more := c.parameters _ _ _ defn ops path
  have tag : j.parameterTag = .UniqueFormalParameters ∨ j.parameterTag = .PropertySetParameterList := by
    cases j <;> first | contradiction | decide
  have bound := ObjectMethods.names defn.layout g pass
  cases on : hasUseStrictDirective (parts.code j) with
  | false =>
    rw [show parts.inner ctx.cfg j = ctx.cfg by simp [Parts.inner,on]] at more ⊢
    exact methodInputs (site.down (ObjectMethods.parameter_position loc defn.layout g)) ops.2 tag bound more
  | true =>
    rw [show parts.inner ctx.cfg j = (Classes.strict ctx).cfg by simp [Classes.strict,Parts.inner,on]] at more ⊢
    exact methodInputs (site.enter (Directive.method_parameters_enter defn g on)) ops.2 tag bound more

end Ecma262.Runtime.EvalCoverage
