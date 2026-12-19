module

public import Ecma262.Runtime.ExpressionCoverage.Arrow.Plain

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Arrow
open Grammar SourceCode AnnexC StrictMode ScriptSyntax ArrowAudit
open StatementAudit.Bindings (Retained)

variable {ctx : Context} {k : NT} {x n : Node} {src : Source} {addr : List Nat}

/-- After source acceptance and induction on subexpressions, only
destructuring patterns, parameter initializers and block statements
remain. The callback receives the actual grammatical head and body. -/
structure Operands (ctx : Context) (x : Node) : Prop where
  parameters : ∀ k head params body, Shape k x head params body → ∀ path,
    StatementAudit.Hoistable.operands ctx.realm ctx.opts (inner ctx.cfg body) (0::path) head
  braces : ∀ k head params ts ρ l f u,
    Shape k x head params (block (k == .AsyncArrowFunction) ts ρ l f u) →
    Retained ctx.grammar (blockGoal (k == .AsyncArrowFunction)) (f.node (blockGoal (k == .AsyncArrowFunction))) →
    ∀ path, ∃ code, Block ctx (inner ctx.cfg (block (k == .AsyncArrowFunction) ts ρ l f u))
      path (k == .AsyncArrowFunction) (f.node (blockGoal (k == .AsyncArrowFunction))) code

theorem ready_script (p : Input ctx k x) (m : k ∈ kinds)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (ih : Smaller ctx x) (operands : Operands ctx x) : Ready ctx x := by
  have stat := static_script p m ok found query aligned
  have mod : ctx.cfg.moduleGoal = false := by rw [aligned]; rfl
  exact ⟨stat,
    fun _ _ _ _ form path => header ok found query mod stat.checked form (operands.parameters _ _ _ _ form path),
    fun _ _ _ _ _ _ _ _ form => concise ih form,operands.braces⟩

theorem typed_script (p : Input ctx k x) (m : k ∈ kinds)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (ih : Smaller ctx x) (operands : Operands ctx x) : Typed ctx x :=
  typed p m (ready_script p m ok found query aligned ih operands)

theorem plain_operands (yes : plain x = true) : Operands ctx x where
  parameters _ _ _ _ form _ :=
    StatementAudit.Hoistable.tree_operands (plain_fields yes form).1 (plain_fields yes form).2.1
  braces _ _ _ _ _ _ _ _ form _ _ := empty_block (plain_fields yes form).2.2

theorem typed_plain (p : Input ctx k x) (m : k ∈ kinds)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (ih : Smaller ctx x) (yes : plain x = true) : Typed ctx x :=
  typed_script p m ok found query aligned ih (plain_operands yes)

end Ecma262.Runtime.ExpressionCoverage.Arrow
