module

public import Ecma262.Runtime.ExpressionCoverage.ObjectMethods.Returns
public import Ecma262.Runtime.ExpressionCoverage.Arrow.Module.Parameters
public import Ecma262.Runtime.ExpressionCoverage.Functions.Module.Static

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.ObjectMethods
open Grammar SourceCode AnnexC StrictMode MethodDefinitionAudit ScriptSyntax
open LegacyAudit (Pass)
open StatementAudit.Hoistable (operands)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {k : MethodDefinitionAudit.Kind} {x core n : Node}
    {p : Parts} {addr path : List Nat} {src : Source} {cfg : Config}
    {r : Realm} {opts : Options}

theorem core_position (pos : Within n x) (d : Definition k x core p) : Within n core := by
  cases d with
  | direct => exact pos
  | wrapped => exact pos.trans ⟨[0],rfl⟩

theorem parameter_position (pos : Within n core) (shape : Layout k core p)
    (actual : k ≠ .getter) : Within n (p.params k) := by
  refine pos.trans ⟨[k.paramsIndex],?_⟩
  cases shape <;> first | contradiction | rfl

theorem checked_module (ok : Accepted .module (sourceFeatures ctx.realm ctx.opts) src n)
    (pos : Within n core) (aligned : ctx.cfg = Entry.module.config (sourceFeatures ctx.realm ctx.opts))
    (shape : Layout k core p) : checkFunction ctx.cfg core = .ok () := by
  obtain ⟨_,found⟩ := pos
  have pass := ModuleStatic.outside ok found
  rw [aligned]
  cases shape <;> exact pass

private theorem inner_module {nt : NT} {f : ParameterAudit.Frame}
    (ok : Accepted .module (sourceFeatures r opts) src n)
    (strict : cfg.strict = true) (mod : cfg.moduleGoal = true)
    (layout : ParameterAudit.Layout nt f)
    (tag : nt = .UniqueFormalParameters ∨ nt = .PropertySetParameterList)
    (pos : Within n (f.node nt)) (bound : Pass (boundNames (f.node nt)))
    (more : operands r opts cfg path (f.node nt)) :
    ParameterAudit.inputs r opts cfg path (f.node nt) := by
  rcases tag with rfl|rfl
  · cases layout with
    | unique params =>
      exact ⟨ModuleParameters.for_layout ok strict mod params (by decide)
        (pos.trans ⟨[0],rfl⟩) bound more.1,trivial⟩
  · cases layout with
    | setter item =>
      exact ⟨ModuleParameters.for_layout ok strict mod item (by decide)
        (pos.trans ⟨[0],rfl⟩) bound more.1,trivial⟩

/-- Getters have no parameter production. For every other form, use the
module site of the actual parameter or list and preserve the module goal
when verifying each identifier, including rest names. -/
theorem header_module (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n core) (strict : cfg.strict = true) (mod : cfg.moduleGoal = true)
    (shape : Layout k core p) (ops : Operands k p)
    (pass : checkFunction cfg core = .ok ())
    (more : operands r opts (p.inner cfg k) path (p.params k)) :
    ParameterAudit.inputs r opts (p.inner cfg k) path (p.params k) := by
  by_cases g : k = .getter
  · subst k
    cases shape
    trivial
  · have on : (p.inner cfg k).strict = true := by simp [Parts.inner,strict]
    exact inner_module ok on mod ops.2 (by cases k <;> first | contradiction | decide)
      (parameter_position pos shape g) (names shape g pass) more

theorem method_module_of_children (ok : Accepted .module (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath true n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .module (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (children : Children ctx x) : Objects.Method ctx x := by
  have strict := Option.some.inj (query.symm.trans (ModuleParameters.strict_at found))
  rw [strict] at aligned
  have mod : ctx.cfg.moduleGoal = true := by rw [aligned]; rfl
  intro k core p d ops path
  have pos := core_position ⟨_,found⟩ d
  have pass := checked_module ok pos aligned d.layout
  exact children.code _ _ _ d ops path pass
    (header_module ok pos strict mod d.layout ops pass (children.parameters _ _ _ d ops path))

/-- Public object-literal methods and class methods use the same
function-body obligations. Placement and key restrictions are separate. -/
theorem method_module (origin : Input ctx .MethodDefinition x)
    (ok : Accepted .module (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath true n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .module (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (ih : Smaller ctx x) (yes : Returns.plain x = true) : Objects.Method ctx x :=
  method_module_of_children ok found query aligned
    (Returns.children origin yes (fun _ _ _ d => FunctionBody.Expressions.of_smaller ih (Returns.position d)))

end Ecma262.Runtime.ExpressionCoverage.ObjectMethods
