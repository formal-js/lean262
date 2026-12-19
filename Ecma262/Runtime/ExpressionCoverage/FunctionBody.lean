module

public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Definitions
public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Flags

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionBody
open Grammar ScriptSyntax LoopAudit
open StatementAudit.Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-- In an ordinary function, the language permits a tail call only
in strict code. The other function kinds stop the query. -/
theorem tail_root {k : NT} {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
    (m : k ∈ kinds) (strict : Bool) :
    Tail.functionRoot strict (.production k ts ρ xs) = (strict && k == .FunctionBody) := by
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> cases strict <;> rfl

theorem entered {ctx : Context} {k : NT} {x : Node} (p : Input ctx k x) (m : k ∈ kinds)
    (test : simple x = true) (ih : Smaller ctx x) (path : List Nat) :
    ∃ program, Compiled ctx x path (ctx.cfg.strict && k == .FunctionBody) program :=
  compiled p m test (Expressions.of_smaller ih (.self _)) path _

end Ecma262.Runtime.ExpressionCoverage.FunctionBody
