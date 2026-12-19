module

public import Ecma262.Runtime.ExpressionCoverage.Weak.Methods.Static
public import Ecma262.Runtime.ExpressionCoverage.Weak.Parameters

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Weak
open Grammar SourceCode AnnexC MethodDefinitionAudit ScriptSyntax
open LegacyAudit (Pass)
open StatementAudit.Hoistable (operands)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {k : MethodDefinitionAudit.Kind} {x core n : Node}
    {p : Parts} {addr path : List Nat} {src : Source} {cfg : Config}
    {r : Realm} {opts : Options}

private theorem method_params {nt : NT} {f : ParameterAudit.Frame}
    (ok : Accepted .script (sourceFeatures r opts) src n)
    (loose : cfg.strict = false) (mod : cfg.moduleGoal = false)
    (layout : ParameterAudit.Layout nt f)
    (tag : nt = .UniqueFormalParameters ∨ nt = .PropertySetParameterList)
    (pos : Within n (f.node nt)) (bound : Pass (boundNames (f.node nt)))
    (more : operands r opts cfg path (f.node nt)) :
    ParameterAudit.inputs r opts cfg path (f.node nt) := by
  rcases tag with rfl|rfl
  · cases layout with
    | unique params =>
      exact ⟨for_layout ok loose mod params (by decide)
        (pos.trans ⟨[0],rfl⟩) bound more.1,trivial⟩
  · cases layout with
    | setter item =>
      exact ⟨for_layout ok loose mod item (by decide)
        (pos.trans ⟨[0],rfl⟩) bound more.1,trivial⟩

theorem method_header_off (ok : Accepted .script (sourceFeatures r opts) src n)
    (pos : Within n core) (loose : cfg.strict = false) (mod : cfg.moduleGoal = false)
    (shape : Layout k core p) (ops : Operands k p)
    (offMode : hasUseStrictDirective (p.code k) = false)
    (more : operands r opts (p.inner cfg k) path (p.params k)) :
    ParameterAudit.inputs r opts (p.inner cfg k) path (p.params k) := by
  by_cases g : k = .getter
  · subst k
    cases shape
    trivial
  · have off : (p.inner cfg k).strict = false := by
      simp [Parts.inner,loose,offMode]
    exact method_params ok off mod ops.2 (by cases k <;> first | contradiction | decide)
      (ObjectMethods.parameter_position pos shape g)
      (ObjectMethods.names shape g (method_checked ok pos shape cfg)) more

theorem method_header (ok : Accepted .script (sourceFeatures r opts) src n)
    (pos : Within n core) (loose : cfg.strict = false) (mod : cfg.moduleGoal = false)
    (shape : Layout k core p) (ops : Operands k p)
    (simple : FunctionBody.simple (p.code k) = true)
    (more : operands r opts (p.inner cfg k) path (p.params k)) :
    ParameterAudit.inputs r opts (p.inner cfg k) path (p.params k) :=
  method_header_off ok pos loose mod shape ops (FunctionBody.noDirective simple) more

/-- Translation in a non-strict context is available even when the actual
method site lies in strict code. The proof uses the original identifier
checks and the fact that these bodies have no local directive. This
asserts compilation with the corresponding metadata. Execution may differ
in the two modes. -/
theorem method (origin : Input ctx .MethodDefinition x)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (loose : ctx.cfg.strict = false)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (ih : Smaller ctx x) (yes : ObjectMethods.Returns.plain x = true) : Objects.Method ctx x := by
  have mod : ctx.cfg.moduleGoal = false := by rw [aligned]; rfl
  have children := ObjectMethods.Returns.children origin yes
    (fun _ _ _ d => FunctionBody.Expressions.of_smaller ih (ObjectMethods.Returns.position d))
  intro k core p d ops path
  have pos := ObjectMethods.core_position ⟨_,found⟩ d
  have test := ((ObjectMethods.Returns.fields d).mp yes).2.2
  exact children.code _ _ _ d ops path (method_checked ok pos d.layout ctx.cfg)
    (method_header ok pos loose mod d.layout ops test (children.parameters _ _ _ d ops path))

end Ecma262.Runtime.ExpressionCoverage.Weak
