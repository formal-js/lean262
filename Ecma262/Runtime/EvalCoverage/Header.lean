module

public import Ecma262.Runtime.EvalCoverage.Methods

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
open ArrowAudit ParameterAudit
variable {f : Frame} {head params b : Node} {cfg : Config}

private theorem formal (site : Site ctx (f.node .ArrowFormalParameters))
    (layout : Layout .ArrowFormalParameters f)
    (names : Pass (boundNames (f.node .ArrowFormalParameters)))
    (more : StatementAudit.Hoistable.operands ctx.realm ctx.opts ctx.cfg path (f.node .ArrowFormalParameters)) :
    inputs ctx.realm ctx.opts ctx.cfg path (f.node .ArrowFormalParameters) := by
  cases layout with
  | parens _ unique _ =>
    cases unique with
    | unique ps =>
      exact ⟨trivial,⟨(site.down ⟨[1,0],rfl⟩).parameters ps (by decide) names more.2.1.1,
        trivial⟩,trivial,trivial⟩

private theorem arrowInputs (form : Shape k x head params b)
    (sub : Site ctx params) (bound : Pass (boundNames head))
    (more : StatementAudit.Hoistable.operands ctx.realm ctx.opts ctx.cfg path head) :
    inputs ctx.realm ctx.opts ctx.cfg path head := by
  cases form with
  | ordinary list _ _ _ =>
    cases list with
    | arrow formals =>
      exact ⟨formal (sub.down ⟨[0],rfl⟩) formals bound more.1,trivial⟩
    | direct id => exact ⟨(sub.down ⟨[0],rfl⟩).binder bound,trivial⟩
  | direct list _ _ _ _ =>
    cases list with
    | asyncId id => exact ⟨(sub.down ⟨[0],rfl⟩).binder bound,trivial⟩
  | covered formals _ _ _ _ =>
    exact ⟨trivial,formal sub formals bound more.2.1,trivial⟩

theorem header (site : Site ctx x) (checked : checkFunction ctx.cfg x = .ok ())
    (form : Shape k x head params b)
    (more : StatementAudit.Hoistable.operands ctx.realm ctx.opts (inner ctx.cfg b) path head) :
    inputs ctx.realm ctx.opts (inner ctx.cfg b) path head := by
  have bound : Pass (boundNames head) := by
    rw [form.static,sequence_ok] at checked
    have h := checked.1
    unfold checkParameters at h
    cases eq : boundNames head with
    | ok => exact ⟨_,rfl⟩
    | error =>
      rw [eq] at h
      cases a : hasUseStrictDirective b <;> cases s : SourceCode.simpleParameters head <;>
        rw [a,s] at h <;> contradiction
  cases on : hasUseStrictDirective b with
  | false =>
    rw [show inner ctx.cfg b = ctx.cfg by simp [inner,on]] at more ⊢
    have loc : Within x params := by
      cases form
      · exact ⟨[0],rfl⟩
      · exact ⟨[1],rfl⟩
      · exact ⟨[0,1],rfl⟩
    exact arrowInputs form (site.down loc) bound more
  | true =>
    rw [show inner ctx.cfg b = (Classes.strict ctx).cfg by simp [inner,on,Classes.strict]] at more ⊢
    exact arrowInputs form (site.enter (Directive.Arrows.parameters_path form on)) bound more

end Ecma262.Runtime.EvalCoverage
