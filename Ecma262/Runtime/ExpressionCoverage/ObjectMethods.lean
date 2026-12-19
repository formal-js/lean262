module

public import Ecma262.Runtime.ExpressionCoverage.ObjectMethods.Plain

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.ObjectMethods
open Grammar SourceCode AnnexC StrictMode MethodDefinitionAudit LoopAudit
open StatementAudit.Hoistable (operands tree_operands)

variable {ctx : Context} {x n : Node} {src : Source} {addr : List Nat}

/-- This interface leaves only the expression-bearing parameter parts
and the translation of the statement body to the caller. Method-specific
checks and every identifier parameter come from the accepted script. -/
structure Children (ctx : Context) (x : Node) : Prop where
  parameters : ∀ k core p, Definition k x core p → Operands k p → ∀ path,
    operands ctx.realm ctx.opts (p.inner ctx.cfg k) (0::path) (p.params k)
  code : ∀ k core p, Definition k x core p → Operands k p → ∀ path,
    checkFunction ctx.cfg core = .ok () →
    ParameterAudit.inputs ctx.realm ctx.opts (p.inner ctx.cfg k) (0::path) (p.params k) →
    ∃ program, Objects.Body ctx core k p path program

theorem method_of_children (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (c : Children ctx x) : Objects.Method ctx x := by
  intro k core p d ops path
  have pass := checked ok found query aligned d
  have mod : ctx.cfg.moduleGoal = false := by rw [aligned]; rfl
  exact c.code k core p d ops path pass
    (header ok found query mod d ops pass (c.parameters k core p d ops path))

theorem children (yes : plain x = true) : Children ctx x where
  parameters _ _ _ d _ _ :=
    tree_operands ((plain_fields d).mp yes).1 ((plain_fields d).mp yes).2.1
  code _ _ _ d _ _ := empty_body ((plain_fields d).mp yes).2.2

/-- All six method alternatives. Objects.Method quantifies over every
layout and parameter grammar witness admitted at this occurrence, with
no restriction on the property's name or the compiler's source path. -/
theorem method (_p : Input ctx .MethodDefinition x)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (yes : plain x = true) : Objects.Method ctx x :=
  method_of_children ok found query aligned (children yes)

end Ecma262.Runtime.ExpressionCoverage.ObjectMethods
