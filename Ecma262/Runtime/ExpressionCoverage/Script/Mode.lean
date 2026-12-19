module

public import Ecma262.Runtime.ExpressionCoverage.Classes.Methods.Static
public import Ecma262.Runtime.ExpressionCoverage.Core
public import Ecma262.Runtime.ExpressionCoverage.Weak.Check
public import Ecma262.Runtime.ExpressionCoverage.Weak.Arrow
public import Ecma262.Runtime.ExpressionCoverage.Weak.Methods
public import Ecma262.Runtime.ExpressionCoverage.Weak.Functions

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Script
open Grammar SourceCode StrictMode AnnexC

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {n x : Node} {addr : List Nat} {ctx : Context} {src : Source} {k : NT}

/-- A strict outer source makes every occurrence strict. A non-strict
outer source can also contain definitions governed by stricter rules. -/
theorem outer_mode (found : occurrence n addr = some x) :
    (scriptIsStrict n) = false ∨
    atPath (scriptIsStrict n) n addr = some (scriptIsStrict n) := by
  cases scriptIsStrict n
  · exact .inl rfl
  · exact .inr (AnnexC.inherited found false)

theorem checked_loose (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (loose : ctx.cfg.strict = false)
    (same : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (m : k ∈ functions) (p : Input ctx k x) :
    checkFunction ctx.cfg x = .ok () := by
  obtain ⟨strict,q⟩ := Classes.mode_at found (scriptIsStrict n) false
  have pass : checkFunction
      {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict} x = .ok () := by
    have h := Arrow.outside ok found q
    dsimp only at h
    rw [p.tag] at h
    simp only [functions,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> exact h
  rw [same,loose]
  cases strict
  · exact pass
  · exact Weak.check pass

end Ecma262.Runtime.ExpressionCoverage.Script
