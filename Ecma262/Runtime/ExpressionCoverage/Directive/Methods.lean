module

public import Ecma262.Runtime.ExpressionCoverage.Directive.Methods.Strict

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Directive
open Grammar SourceCode StrictMode AnnexC MethodDefinitionAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1950000

variable {ctx : Context} {x n : Node} {addr : List Nat} {src : Source}

private theorem prior {k : MethodDefinitionAudit.Kind} {core : Node} {p : Parts}
    (d : Definition k x core p) (yes : methodBody x = true)
    (no : hasUseStrictDirective (p.code k) = false) : ParameterOperands.methodBody x = true :=
  (ParameterOperands.methodBody_iff d).mpr (off ((methodBody_iff d).mp yes) no)

/-- An own directive selects strict compilation for the parameters and
body. The computed method key retains the enclosing configuration. -/
theorem methods (p : Input ctx .MethodDefinition x) (s : Supply ctx x)
    (yes : methodBody x = true) : ObjectMethods.Children ctx x where
  parameters k core parts d ops path := by
    cases directive : hasUseStrictDirective (parts.code k) with
    | false =>
      exact (ParameterOperands.methods p s.toSupply (prior d yes directive)).parameters k core parts d ops path
    | true => exact strict_parameters p s d ops directive (0::path)
  code k core parts d ops path := by
    cases directive : hasUseStrictDirective (parts.code k) with
    | false =>
      exact (ParameterOperands.methods p s.toSupply (prior d yes directive)).code k core parts d ops path
    | true => exact strict_body p s d ((methodBody_iff d).mp yes) directive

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
  refine children.code _ _ _ d ops path (Weak.method_checked ok pos d.layout ctx.cfg) ?_
  have args := children.parameters _ _ _ d ops path
  cases directive : hasUseStrictDirective (parts.code k) with
  | false =>
    exact Weak.method_header ok pos loose mod d.layout ops
      (off ((methodBody_iff d).mp yes) directive) args
  | true => exact method_header ok found mod d ops directive args

end Ecma262.Runtime.ExpressionCoverage.Directive
