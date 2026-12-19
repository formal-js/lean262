module

public import Ecma262.Runtime.ExpressionCoverage.Functions.Module.Static
public import Ecma262.Runtime.ExpressionCoverage.Functions.Returns
public import Ecma262.Runtime.ExpressionCoverage.Arrow.Module.Parameters

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Functions
open Grammar SourceCode AnnexC StrictMode

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {k : NT} {x n : Node} {src : Source} {addr : List Nat}
    {d : Form} {features : Features}

private theorem module_layer (d : Form) (cfg : Config) :
    checkScope d.body = checkScope d.block ∧ validLabelsFor cfg d.body = validLabelsFor cfg d.block := by
  have eq (q : Labels.Check) : Labels.inspect q d.body {} = Labels.inspect q d.block {} := by
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> first | rfl | exact Bool.or_false _
  refine ⟨?_,?_⟩
  · rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> rfl
  · simp only [validLabelsFor,validLabels,containsDuplicateLabels,containsUndefinedBreakTarget,
      containsUndefinedContinueTarget,eq]

/-- Strictness is inherited from the module goal, independently of
local directives. The early function checks and the labels and scope
checks of the enclosed FunctionBody are taken at their actual addresses. -/
theorem static_module (ok : Accepted .module features src n)
    (found : occurrence n addr = some d.node)
    (aligned : ctx.cfg = Entry.module.config features) : Static ctx d := by
  have defn := ModuleStatic.outside ok found
  have inside := occurrence_append found (body_pos d true false).1
  obtain ⟨labels,scope⟩ := ModuleStatic.statements ok inside rfl
  obtain ⟨code,targets⟩ := module_layer d (Entry.module.config features)
  refine ⟨?_,code.trans scope,?_⟩
  · rw [aligned]
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> exact defn
  · rw [aligned,Form.inner_of_strict d rfl]
    exact targets.trans labels

theorem ready_module (ok : Accepted .module (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath true n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .module (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (more : Operands ctx x) : Ready ctx x := by
  have strict := Option.some.inj (query.symm.trans (inherited found false))
  rw [strict] at aligned
  intro d eq good
  subst x
  have checked := static_module ok found aligned
  refine ⟨checked,fun path => ?_⟩
  obtain ⟨params,program,body,lex,vars,brk,cont⟩ := more d rfl good checked path
  have pos : Within n d.parameters := ⟨_,occurrence_append found (param_occurrence d)⟩
  have same : d.inner ctx.cfg = ctx.cfg := by rw [aligned]; exact Form.inner_of_strict d rfl
  refine ⟨program,?_,body,lex,vars,brk,cont⟩
  exact ModuleParameters.for_layout ok (by rw [same];exact strict)
    (by rw [same,aligned];rfl) good.1 (by decide) pos (parameter_names checked) params

/-- The returned expression may be any supported strict descendant.
The syntax test enforces simple statement lists and identifier
parameters, while source acceptance supplies validation and binding names. -/
theorem typed_module (p : Input ctx k x) (m : k ∈ kinds)
    (ok : Accepted .module (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath true n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .module (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (ih : Smaller ctx x) (yes : Returns.simple x = true) : Typed ctx x := by
  apply typed p m
  apply ready_module ok found query aligned
  apply Returns.operands p yes
  rintro d rfl
  exact FunctionBody.Expressions.of_smaller ih (child (FunctionBody.Expression.member d)).position

end Ecma262.Runtime.ExpressionCoverage.Functions
