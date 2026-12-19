module

public import Ecma262.Runtime.ExpressionCoverage.ParameterOperands.Methods.Validity
public import Ecma262.Runtime.ExpressionCoverage.ParameterOperands.Layout

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.ParameterOperands
open Grammar SourceCode StrictMode AnnexC MethodDefinitionAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {x n : Node} {addr : List Nat} {src : Source}

/-- For ordinary, generator and async methods, including setters, the
formal parameters can have patterns and defaults. A getter has only a
synthetic empty list. Each return operand uses its own smaller subtree. -/
theorem methods (p : Input ctx .MethodDefinition x) (s : Supply ctx x)
    (yes : methodBody x = true) : ObjectMethods.Children ctx x where
  parameters k core parts d ops path := by
    by_cases g : k = .getter
    · subst k
      cases d.layout
      trivial
    obtain ⟨pos,valid⟩ := method_parameters p d g yes
    have same : parts.inner ctx.cfg k = ctx.cfg := by
      simp [Parts.inner,FunctionBody.noDirective ((methodBody_iff d).mp yes)]
    rw [same]
    exact layout s ops.2 pos valid (0::path)
  code _ _ _ d _ _ := ObjectMethods.Returns.body p d ((methodBody_iff d).mp yes)
    (FunctionBody.Expressions.of_smaller s.smaller (ObjectMethods.Returns.position d))

theorem method_script (p : Input ctx .MethodDefinition x)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (s : Supply ctx x) (yes : methodBody x = true) : Objects.Method ctx x :=
  ObjectMethods.method_of_children ok found query aligned (methods p s yes)

theorem method_module (p : Input ctx .MethodDefinition x)
    (ok : Accepted .module (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath true n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .module (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (s : Supply ctx x) (yes : methodBody x = true) : Objects.Method ctx x :=
  ObjectMethods.method_module_of_children ok found query aligned (methods p s yes)

/-- An accepted script may contain a stricter source region than the
compiler context supplied for a subtree. The identifier checks remain
available at every actual binding occurrence in that subtree. -/
theorem method_loose (p : Input ctx .MethodDefinition x)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (loose : ctx.cfg.strict = false)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (s : Supply ctx x) (yes : methodBody x = true) : Objects.Method ctx x := by
  have mod : ctx.cfg.moduleGoal = false := by rw [aligned]; rfl
  have children := methods p s yes
  intro k core parts d ops path
  have pos := ObjectMethods.core_position ⟨_,found⟩ d
  have test := (methodBody_iff d).mp yes
  exact children.code _ _ _ d ops path (Weak.method_checked ok pos d.layout ctx.cfg)
    (Weak.method_header ok pos loose mod d.layout ops test (children.parameters _ _ _ d ops path))

end Ecma262.Runtime.ExpressionCoverage.ParameterOperands
