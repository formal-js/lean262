module

public import Ecma262.Runtime.ExpressionCoverage.Weak.Parameters
public import Ecma262.Runtime.ExpressionCoverage.Functions.Returns

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Weak
open Grammar SourceCode AnnexC StrictMode Functions

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {ctx : Context} {k : NT} {x n : Node} {src : Source} {addr : List Nat}

/-- This is the additional induction case needed when an outer sloppy
script contains a strict region. Compilation of the actual class still
uses the strict context. This lemma supplies the weaker obligation for
an arbitrary descendant demanded by Smaller. -/
theorem function (p : Input ctx k x) (m : k ∈ kinds)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (loose : ctx.cfg.strict = false)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (checked : checkFunction ctx.cfg x = .ok ())
    (ih : Smaller ctx x) (yes : Returns.simple x = true) : Typed ctx x := by
  apply typed p m
  have more := Returns.operands p yes (by
    rintro d rfl
    exact FunctionBody.Expressions.of_smaller ih (child (FunctionBody.Expression.member d)).position)
  intro d eq good
  subst x
  have simple := ((Returns.simple_iff d).mp yes).2.2
  obtain ⟨scope,labels⟩ := Returns.checks simple (d.inner ctx.cfg)
  have static : Static ctx d := ⟨checked,scope,labels⟩
  refine ⟨static,fun path => ?_⟩
  obtain ⟨params,program,body,lex,vars,brk,cont⟩ := more d rfl good static path
  have pos : Within n d.parameters := ⟨_,occurrence_append found (param_occurrence d)⟩
  have same : (d.inner ctx.cfg).strict = false := by
    simp [Form.inner,loose,FunctionBody.noDirective simple]
  have mod : (d.inner ctx.cfg).moduleGoal = false := by rw [aligned]; rfl
  exact ⟨program,for_layout ok same mod good.1 (by decide) pos (parameter_names static) params,
    body,lex,vars,brk,cont⟩

end Ecma262.Runtime.ExpressionCoverage.Weak
