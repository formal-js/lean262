module

public import Ecma262.Runtime.ExpressionCoverage.ParameterOperands.Functions
public import Ecma262.Runtime.ExpressionCoverage.Classes.Static

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Directive
open Grammar SourceCode AnnexC StrictMode
open Functions (Form)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {d : Form} {n : Node} {src : Source} {addr path : List Nat}

/-- The parameter and body configuration becomes strict under the
directive regardless of the source site's inherited mode. -/
theorem function_inner (d : Form) (yes : hasUseStrictDirective d.body = true) (ctx : Context) :
    d.inner ctx.cfg = (Classes.strict ctx).cfg := by
  simp [Form.inner,yes,Classes.strict]

/-- A non-strict expression induction can reach an occurrence below a
strict region. Query its actual mode to obtain the identifier checks.
The directive makes the inner configuration agree with the compiler's
configuration even if the occurrence itself was checked more strictly. -/
theorem actual_parameters (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some d.node)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (good : d.Good) (yes : hasUseStrictDirective d.body = true)
    (more : StatementAudit.Hoistable.operands ctx.realm ctx.opts (d.inner ctx.cfg) (0::path) d.parameters) :
    ParameterAudit.inputs ctx.realm ctx.opts (d.inner ctx.cfg) (0::path) d.parameters := by
  obtain ⟨strict,query⟩ := Classes.mode_at found (scriptIsStrict n) false
  let actual : Context := {ctx with cfg := {ctx.cfg with strict}}
  have same : actual.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict} :=
    congrArg (fun cfg : Config => {cfg with strict}) aligned
  have static := Functions.static_script (ctx := actual) ok found query same
  have eq : d.inner actual.cfg = d.inner ctx.cfg := by
    rw [function_inner d yes actual,function_inner d yes ctx]
    rfl
  rw [←eq] at more ⊢
  exact Functions.parameter_inputs (ctx := actual) ok found query (by rw [same]; rfl) good static more

theorem directive_children (yes : hasUseStrictDirective d.body = true) :
    entersStrictFunction d.node d.parameters = true ∧ entersStrictFunction d.node d.body = true := by
  have used : d.node.children.any (fun n => n.symbol.any isBody && hasUseStrictDirective n) = true := by
    refine List.any_eq_true.mpr ⟨d.body,FunctionBody.Expression.member d,Bool.and_eq_true_iff.mpr ⟨?_,yes⟩⟩
    unfold Form.body
    cases d.async <;> cases d.generator <;> rfl
  have params : functionCode d.kind .FormalParameters = true := by
    unfold Form.kind Functions.goal
    cases d.async <;> cases d.generator <;> rfl
  have code : functionCode d.kind (FunctionBody.Expression.bodyKind d) = true := by
    unfold Form.kind Functions.goal FunctionBody.Expression.bodyKind
    cases d.async <;> cases d.generator <;> rfl
  change (functionCode d.kind .FormalParameters && _) = true ∧
    (functionCode d.kind (FunctionBody.Expression.bodyKind d) && _) = true
  exact ⟨Bool.and_eq_true_iff.mpr ⟨params,used⟩,
    Bool.and_eq_true_iff.mpr ⟨code,used⟩⟩

end Ecma262.Runtime.ExpressionCoverage.Directive
