module

public import Ecma262.Runtime.ExpressionCoverage.Weak.Arrow.Static
public import Ecma262.Runtime.ExpressionCoverage.Weak.Parameters

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Weak
open Grammar SourceCode AnnexC ArrowAudit
open ParameterAudit (Frame)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {ctx : Context} {k : NT} {x n head params body : Node} {src : Source}
    {path addr : List Nat} {ts l u : Grammar.Stream}
    {ρ : Env} {f : Frame} {cfg : Config} {async : Bool}

open LegacyAudit (Pass)
open StatementAudit.Hoistable (operands)
open ParameterAudit (inputs Layout)

namespace Arrows

variable {r : Realm} {opts : ScriptSyntax.Options}

private theorem formal (ok : Accepted .script (sourceFeatures r opts) src n)
    (loose : cfg.strict = false) (mod : cfg.moduleGoal = false)
    (layout : Layout .ArrowFormalParameters f) (pos : Within n (f.node .ArrowFormalParameters))
    (names : Pass (boundNames (f.node .ArrowFormalParameters)))
    (more : operands r opts cfg path (f.node .ArrowFormalParameters)) :
    inputs r opts cfg path (f.node .ArrowFormalParameters) := by
  cases layout with
  | parens _ unique _ =>
    cases unique with
    | unique params =>
      exact ⟨trivial,⟨for_layout ok loose mod params (by decide)
        (pos.trans ⟨[1,0],rfl⟩) names more.2.1.1,trivial⟩,trivial,trivial⟩

/-- Neither the expression form nor a block with at most a return can
contain a strict directive. The original parameter positions still refer
to the strictness checked in the enclosing script. -/
theorem header_no_directive (ok : Accepted .script (sourceFeatures r opts) src n)
    (found : occurrence n addr = some x) (loose : cfg.strict = false) (mod : cfg.moduleGoal = false)
    (checked : checkFunction cfg x = .ok ()) (form : Shape k x head params body)
    (fresh : hasUseStrictDirective body = false)
    (more : operands r opts (inner cfg body) (0::path) head) :
    inputs r opts (inner cfg body) (0::path) head := by
  have bound := Ecma262.Runtime.ExpressionCoverage.Arrow.names checked form
  have pos : Within n x := ⟨_,found⟩
  have off : (inner cfg body).strict = false := by simp [inner,loose,fresh]
  have goal : (inner cfg body).moduleGoal = false := mod
  cases form with
  | ordinary list _ _ _ =>
    cases list with
    | arrow formals =>
      exact ⟨formal ok off goal formals (pos.trans ⟨[0,0],rfl⟩) bound more.1,trivial⟩
    | direct id =>
      exact ⟨identifier_input (f := id) ok off goal (pos.trans ⟨[0,0],rfl⟩) bound,trivial⟩
  | direct list _ _ _ _ =>
    cases list with
    | asyncId id =>
      exact ⟨identifier_input (f := id) ok off goal (pos.trans ⟨[1,0],rfl⟩) bound,trivial⟩
  | covered formals _ _ _ _ =>
    exact ⟨trivial,formal ok off goal formals (pos.trans ⟨[0,1],rfl⟩) bound more.2.1,trivial⟩

theorem header (ok : Accepted .script (sourceFeatures r opts) src n)
    (found : occurrence n addr = some x) (loose : cfg.strict = false) (mod : cfg.moduleGoal = false)
    (checked : checkFunction cfg x = .ok ()) (form : Shape k x head params body)
    (yes : Arrow.Returns.plain x = true)
    (more : operands r opts (inner cfg body) (0::path) head) :
    inputs r opts (inner cfg body) (0::path) head :=
  header_no_directive ok found loose mod checked form (no_directive yes form) more

end Arrows

/-- Support a query made with strict mode off, even at a source
occurrence inside a strict region. Function checks use the requested
configuration, and binding positions use the accepted script. -/
theorem arrow (p : Input ctx k x) (m : k ∈ Arrow.kinds)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (loose : ctx.cfg.strict = false)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (checked : checkFunction ctx.cfg x = .ok ())
    (ih : Smaller ctx x) (yes : Arrow.Returns.plain x = true) : Typed ctx x := by
  have mod : ctx.cfg.moduleGoal = false := by rw [aligned]; rfl
  have more := Arrow.Returns.operands p ih yes
  exact Arrow.typed p m ⟨Arrows.stat checked yes,
    fun _ _ _ _ form path => Arrows.header ok found loose mod checked form yes
      (more.parameters _ _ _ _ form path),
    fun _ _ _ _ _ _ _ _ form => Arrow.concise ih form,more.braces⟩

end Ecma262.Runtime.ExpressionCoverage.Weak
