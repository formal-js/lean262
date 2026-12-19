module

public import Ecma262.Runtime.ExpressionCoverage.ParameterOperands.Arrow.Shape
public import Ecma262.Runtime.ExpressionCoverage.ParameterOperands.Layout
public import Ecma262.Runtime.ExpressionCoverage.Arrow.Module

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.ParameterOperands
open Grammar SourceCode AnnexC StrictMode ArrowAudit
open ParameterAudit (Frame)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {ctx : Context} {k : NT} {x n head params body : Node} {src : Source}
    {path addr : List Nat} {ts l u : Grammar.Stream}
    {ρ : Env} {f : Frame} {cfg : Config} {async : Bool}

theorem arrow (p : Input ctx k x) (s : Supply ctx x) (yes : arrows x = true) :
    Arrow.Operands ctx x := by
  constructor
  · intro j hd ps b form path
    have fresh : inner ctx.cfg b = ctx.cfg := by simp [inner,Arrows.no_directive yes form]
    rw [fresh]
    have valid := Arrows.valid_head p.valid yes form
    obtain ⟨mem,_,_,h,rfl⟩ := Arrows.head_layout form
    exact layout s h (ExpressionCoverage.child mem).position valid (0::path)
  · intro j hd ps ts ρ l f u form _ path
    have same : k = j := by
      have actual : x.symbol = some j := by cases form <;> rfl
      exact Option.some.inj (p.tag.symm.trans actual)
    subst j
    exact FunctionBody.Braces.body p form (Arrows.block_test yes form)
      (FunctionBody.Expressions.of_smaller s.smaller (FunctionBody.Braces.position form)) path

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
    fun _ _ _ _ form path => Weak.Arrows.header_no_directive ok found loose mod checked form
      (Arrows.no_directive yes form) (more.parameters _ _ _ _ form path),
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

end Ecma262.Runtime.ExpressionCoverage.ParameterOperands
