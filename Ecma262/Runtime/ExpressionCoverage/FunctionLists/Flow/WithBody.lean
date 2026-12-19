module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Jumps

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow
open Grammar ScriptSyntax LoopAudit FunctionBody Declarations
open StatementAudit.Conditional (one two)
open Iteration (after)
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {ctx : Context} {root x y : Node} {ts us vs ws a b kw lp rp sep it br dk semi : Grammar.Stream}
  {ρ σ τ υ α β φ κ : Env} {xs ys zs ls rs : List Node} {path : List Nat} {tail allow inner : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p q : ScriptBody}
  {k j : NT} {test : Syntax.Expr}


namespace WithBody

theorem valid (v : Valid ctx (.production .WithStatement ts ρ xs))
    (mem : .production j us σ ys ∈ xs) : Valid ctx (.production j us σ ys) := by
  refine v.child mem ?_
  intro rest
  cases ctx.cfg.strict <;> rfl

theorem compiled
    (ok : accepted r opts cfg (.production .WithStatement ts ρ
      (one kw lp (.production .Expression us σ ys) rp (.production .Statement a α xs))) = .ok ())
    (good : compile r opts (.production .Expression us σ ys) (2::path) cfg false = .ok (.expr test))
    (left : compile r opts (.production .Statement a α xs) (4::path) cfg tail = .ok (.body p)) :
    compile r opts (.production .WithStatement ts ρ (one kw lp (.production .Expression us σ ys) rp
      (.production .Statement a α xs))) path cfg tail =
      .ok (.body (p.nested (.with test.code p.code))) := by
  let children := one kw lp (.production .Expression us σ ys) rp (.production .Statement a α xs)
  have parts : pieces r opts .WithStatement children path cfg tail =
      .ok [.word (Node.terminal kw).text,.word (Node.terminal lp).text,
        .expr test,.word (Node.terminal rp).text,.body p] := by
    have guard : Tail.child .WithStatement children 2 = false := rfl
    have arm : Tail.child .WithStatement children 4 = true := rfl
    unfold children one at guard arm ⊢
    unfold compile at good left
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,Nat.reduceAdd,guard,arm,Bool.and_true,Bool.true_and,Bool.and_false,Bool.false_and,good,left]
    rfl
  have lax : cfg.strict = false := by
    cases strict : cfg.strict
    · rfl
    · simp [accepted,validStatementNode,Node.symbol,strict] at ok
  unfold accepted at ok
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [ok]; whnf; arg 2
    change pieces r opts .WithStatement children path cfg tail
    rw [parts]
  cases cfg
  cases lax
  rfl

end WithBody
end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow
