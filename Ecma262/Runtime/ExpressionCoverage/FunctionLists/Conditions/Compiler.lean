module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions.Syntax

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions
open Grammar ScriptSyntax LoopAudit FunctionBody Declarations
open StatementAudit.Conditional (one two)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {ctx : Context} {root x y z : Node} {ts us vs a b kw lp rp sep : Grammar.Stream}
    {ρ σ τ α β : Env} {xs ys zs : List Node} {k : NT} {path : List Nat} {tail : Bool}
    {r : Realm} {cfg : Config} {opts : Options} {yes no : IR.Stmt} {test : Syntax.Expr}

variable {ls rs : List Node} {j : NT} {run : IR.Stmt}

theorem compiled
    (valid : accepted r opts cfg (.production .IfStatement ts ρ xs) = .ok ())
    (parts : pieces r opts .IfStatement xs path cfg tail = .ok (.word w :: ps)) :
    compile r opts (.production .IfStatement ts ρ xs) path cfg tail =
      ScriptSyntax.production r cfg opts .IfStatement (.word w :: ps) := by
  unfold accepted at valid
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [valid]; whnf; arg 2
    change pieces r opts _ xs path cfg tail
    rw [parts]
  rfl

theorem lower
    (code : compile r opts (.production j ts ρ xs) path cfg tail = .ok p)
    (ok : (j == .FunctionDeclaration) = false) :
    (do let part ← (Node.production j ts ρ xs).fold (compileNode r opts) path cfg tail
        ScriptSyntax.ifArm cfg (some (.production j ts ρ xs)) part) = .ok p := by
  unfold compile at code
  rw [code]
  change ifArm cfg _ p = _
  simp [ifArm,Node.symbol,ok]
  rfl

theorem one_valid
    (l : isLabelledFunction (.production .Statement a α ls) = false) :
    accepted r opts cfg (.production .IfStatement ts ρ
      (one kw lp (.production .Expression us σ ys) rp (.production .Statement a α ls))) = .ok () := by
  simp [accepted,validStatementNode,StatementErrors.direct,Node.symbol,one,Node.children,l]
  rfl

theorem two_valid
    (l : isLabelledFunction (.production .Statement a α ls) = false)
    (h : isLabelledFunction (.production .Statement b β rs) = false) :
    accepted r opts cfg (.production .IfStatement ts ρ
      (two kw lp (.production .Expression us σ ys) rp (.production .Statement a α ls)
        sep (.production .Statement b β rs))) = .ok () := by
  simp [accepted,validStatementNode,StatementErrors.direct,Node.symbol,two,Node.children,l,h]
  rfl

/-- The test never receives the incoming tail flag. Each statement arm
does receive it, with the index including the three earlier terminals. -/
theorem single
    (l : isLabelledFunction (.production .Statement a α ls) = false)
    (good : compile r opts (.production .Expression us σ ys) (2::path) cfg false = .ok (.expr test))
    (left : compile r opts (.production .Statement a α ls) (4::path) cfg tail = .ok (.body {code := yes})) :
    compile r opts (.production .IfStatement ts ρ (one kw lp (.production .Expression us σ ys) rp
      (.production .Statement a α ls))) path cfg tail =
      .ok (.body {code := .ifThen test.code yes}) := by
  let children := one kw lp (.production .Expression us σ ys) rp (.production .Statement a α ls)
  have parts : pieces r opts .IfStatement children path cfg tail =
      .ok [.word (Node.terminal kw).text,.word (Node.terminal lp).text,
        .expr test,.word (Node.terminal rp).text,.body {code := yes}] := by
    have guard : Tail.child .IfStatement children 2 = false := rfl
    have arm : Tail.child .IfStatement children 4 = true := rfl
    unfold children one at guard arm ⊢
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,beq_self_eq_true,ite_true,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Nat.reduceAdd,guard,arm,Bool.and_true,Bool.true_and,Bool.and_false,Bool.false_and,lower good rfl,
      lower left rfl]
    rfl
  rw [compiled (one_valid l) parts];rfl

theorem double
    (l : isLabelledFunction (.production .Statement a α ls) = false)
    (h : isLabelledFunction (.production .Statement b β rs) = false)
    (good : compile r opts (.production .Expression us σ ys) (2::path) cfg false = .ok (.expr test))
    (left : compile r opts (.production .Statement a α ls) (4::path) cfg tail = .ok (.body {code := yes}))
    (right : compile r opts (.production .Statement b β rs) (6::path) cfg tail = .ok (.body {code := no})) :
    compile r opts (.production .IfStatement ts ρ (two kw lp (.production .Expression us σ ys) rp
      (.production .Statement a α ls) sep (.production .Statement b β rs))) path cfg tail =
      .ok (.body {code := .ifElse test.code yes no}) := by
  let children := two kw lp (.production .Expression us σ ys) rp (.production .Statement a α ls)
    sep (.production .Statement b β rs)
  have parts : pieces r opts .IfStatement children path cfg tail =
      .ok [.word (Node.terminal kw).text,.word (Node.terminal lp).text,
        .expr test,.word (Node.terminal rp).text,.body {code := yes},
        .word (Node.terminal sep).text,.body {code := no}] := by
    have guard : Tail.child .IfStatement children 2 = false := rfl
    have arm : Tail.child .IfStatement children 4 = true := rfl
    have alt : Tail.child .IfStatement children 6 = true := rfl
    unfold children two at guard arm alt ⊢
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,beq_self_eq_true,ite_true,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Nat.reduceAdd,guard,arm,alt,Bool.and_true,Bool.true_and,Bool.and_false,Bool.false_and,lower good rfl,lower left rfl,
      lower right rfl]
    rfl
  rw [compiled (two_valid l h) parts];rfl

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions
