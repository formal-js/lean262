module

public import Ecma262.Runtime.ExpressionCoverage.Directive.Arrow.Blocks

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Directive
open Grammar SourceCode AnnexC StrictMode ArrowAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {ctx : Context} {k : NT} {x n head params body : Node} {src : Source}
    {addr : List Nat}

theorem arrow (p : Input ctx k x) (s : Supply ctx x) (yes : arrows x = true) :
    Arrow.Operands ctx x := by
  constructor
  · exact fun _ _ _ _ form => Arrows.parameters s p.valid form
  · intro j hd ps ts ρ l f u form _ path
    have same : k = j := by
      have actual : x.symbol = some j := by cases form <;> rfl
      exact Option.some.inj (p.tag.symm.trans actual)
    subst j
    exact Arrows.braces p s form (Arrows.block_test yes form) path

theorem arrow_loose (p : Input ctx k x) (m : k ∈ Arrow.kinds)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (loose : ctx.cfg.strict = false)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (checked : checkFunction ctx.cfg x = .ok ())
    (s : Supply ctx x) (yes : arrows x = true) : Typed ctx x := by
  have mod : ctx.cfg.moduleGoal = false := by rw [aligned]; rfl
  have more := arrow p s yes
  exact Arrow.typed p m ⟨Arrows.stat checked yes,
    fun _ _ _ _ form path => Arrows.header (ctx := ctx) ok found loose mod checked form
      (more.parameters _ _ _ _ form path),
    fun _ _ _ _ _ _ _ _ form => Arrow.concise s.smaller form,more.braces⟩

theorem arrow_script (p : Input ctx k x) (m : k ∈ Arrow.kinds)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (s : Supply ctx x) (yes : arrows x = true) : Typed ctx x :=
  Arrow.typed_script p m ok found query aligned s.smaller (arrow p s yes)

theorem arrow_module (p : Input ctx k x) (m : k ∈ Arrow.kinds)
    (ok : Accepted .module (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath true n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .module (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (s : Supply ctx x) (yes : arrows x = true) : Typed ctx x :=
  Arrow.typed p m (Arrow.ready_module p m ok found query aligned s.smaller (arrow p s yes))

end Ecma262.Runtime.ExpressionCoverage.Directive
