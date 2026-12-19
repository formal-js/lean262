module

public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series.List

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series
open Grammar ScriptSyntax LoopAudit Declarations

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {x : Node} {ts us : Grammar.Stream} {ρ σ : Env}

def body (ts : Grammar.Stream) (ρ : Env) (us : Grammar.Stream) (σ : Env) (x : Node) :=
  Node.production .FunctionBody ts ρ [.production .FunctionStatementList us σ [x]]

theorem shape (test : items x = true) : ∃ t r xs, x = .production .StatementList t r xs := by
  fun_induction items x <;> first | contradiction | exact ⟨_,_,_,rfl⟩

theorem scope (test : items x = true) : scopes (body ts ρ us σ x) = .ok (.same {}) := by
  obtain ⟨_,_,_,rfl⟩ := shape test
  change (do return Scopes.same (← scopes _).top : Declarations.Result) = _
  rw [scopes_empty test]
  rfl

theorem ordered (p : Input ctx .FunctionBody (body ts ρ us σ x))
    (test : items x = true) (expr : Children ctx (body ts ρ us σ x))
    (path : List Nat) (tail : Bool) :
    ∃ runs, Order ctx x (0::0::path) tail runs := by
  obtain ⟨_,_,_,rfl⟩ := shape test
  have first := sub p (by decide) (.head _)
  have second := sub first (by decide) (.head _)
  exact order second test ((expr.down (.head _)).down (.head _)) (0::0::path) tail

theorem Order.body_compiled {runs : List IR.Stmt} {path : List Nat} {tail : Bool}
    (order : Order ctx x (0::0::path) tail runs) :
    compile ctx.realm ctx.opts (body ts ρ us σ x) path ctx.cfg tail =
      .ok (.body (.list (runs.map pack))) := by
  have h := order.compiled
  refine pass .fn (pass .statements ?_)
  simpa only [show ∀ x : Node, Tail.child .FunctionBody [x] 0 = true from fun _ => rfl,
    show ∀ x : Node, Tail.child .FunctionStatementList [x] 0 = true from fun _ => rfl,
    Bool.and_true,Bool.true_and] using h

theorem compiled (p : Input ctx .FunctionBody (body ts ρ us σ x))
    (test : items x = true) (expr : Children ctx (body ts ρ us σ x))
    (path : List Nat) (tail : Bool) :
    ∃ runs : List IR.Stmt, compile ctx.realm ctx.opts (body ts ρ us σ x) path ctx.cfg tail =
      .ok (.body (.list (runs.map pack))) := by
  obtain ⟨_,h⟩ := ordered p test expr path tail
  exact ⟨_,h.body_compiled⟩

end Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series
