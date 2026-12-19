module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Iteration.Syntax

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Iteration
open Grammar ScriptSyntax LoopAudit FunctionBody Declarations
open StatementAudit.Conditional (one two)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {ctx : Context} {root x y z : Node} {ts us vs a b kw lp rp sep it br dk semi : Grammar.Stream}
    {ρ σ τ α β φ κ : Env} {xs ys zs : List Node} {k : NT} {path : List Nat} {tail : Bool}
    {r : Realm} {cfg : Config} {opts : Options} {yes no : ScriptBody} {test : Syntax.Expr}

variable {ls rs : List Node} {j : NT}

/-- The test never receives the incoming tail flag. Each statement arm
does receive it, with the index including the three earlier terminals. -/
theorem single
    (l : isLabelledFunction (.production .Statement a α ls) = false)
    (good : compile r opts (.production .Expression us σ ys) (2::path) cfg false = .ok (.expr test))
    (left : compile r opts (.production .Statement a α ls) (4::path) cfg tail = .ok (.body yes)) :
    compile r opts (.production .IfStatement ts ρ (one kw lp (.production .Expression us σ ys) rp
      (.production .Statement a α ls))) path cfg tail =
      .ok (.body (yes.nested (.ifThen test.code yes.code))) := by
  let children := one kw lp (.production .Expression us σ ys) rp (.production .Statement a α ls)
  have parts : pieces r opts .IfStatement children path cfg tail =
      .ok [.word (Node.terminal kw).text,.word (Node.terminal lp).text,
        .expr test,.word (Node.terminal rp).text,.body yes] := by
    have guard : Tail.child .IfStatement children 2 = false := rfl
    have arm : Tail.child .IfStatement children 4 = true := rfl
    unfold children one at guard arm ⊢
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,beq_self_eq_true,ite_true,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Nat.reduceAdd,guard,arm,Bool.and_true,Bool.true_and,Bool.and_false,Bool.false_and,Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions.lower good rfl,Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions.lower left rfl]
    rfl
  rw [Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions.compiled (Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions.one_valid l) parts];rfl

theorem double
    (l : isLabelledFunction (.production .Statement a α ls) = false)
    (h : isLabelledFunction (.production .Statement b β rs) = false)
    (good : compile r opts (.production .Expression us σ ys) (2::path) cfg false = .ok (.expr test))
    (left : compile r opts (.production .Statement a α ls) (4::path) cfg tail = .ok (.body yes))
    (right : compile r opts (.production .Statement b β rs) (6::path) cfg tail = .ok (.body no)) :
    compile r opts (.production .IfStatement ts ρ (two kw lp (.production .Expression us σ ys) rp
      (.production .Statement a α ls) sep (.production .Statement b β rs))) path cfg tail =
      .ok (.body ((ScriptBody.list [yes,no]).nested (.ifElse test.code yes.code no.code))) := by
  let children := two kw lp (.production .Expression us σ ys) rp (.production .Statement a α ls)
    sep (.production .Statement b β rs)
  have parts : pieces r opts .IfStatement children path cfg tail =
      .ok [.word (Node.terminal kw).text,.word (Node.terminal lp).text,
        .expr test,.word (Node.terminal rp).text,.body yes,
        .word (Node.terminal sep).text,.body no] := by
    have guard : Tail.child .IfStatement children 2 = false := rfl
    have arm : Tail.child .IfStatement children 4 = true := rfl
    have alt : Tail.child .IfStatement children 6 = true := rfl
    unfold children two at guard arm alt ⊢
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,beq_self_eq_true,ite_true,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Nat.reduceAdd,guard,arm,alt,Bool.and_true,Bool.true_and,Bool.and_false,Bool.false_and,Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions.lower good rfl,Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions.lower left rfl,
      Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions.lower right rfl]
    rfl
  rw [Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions.compiled (Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions.two_valid l h) parts];rfl


/-- These two loop forms preserve the raw grammar terminals. The
compiler tags the resulting body with both ways to enter the loop. -/
theorem pre
    (l : isLabelledFunction (.production .Statement a α ls) = false)
    (good : compile r opts (.production .Expression us σ ys) (2::path) cfg false = .ok (.expr test))
    (inner : compile r opts (.production .Statement a α ls) (4::path) cfg tail = .ok (.body yes)) :
    compile r opts (.production .WhileStatement ts ρ (one kw lp (.production .Expression us σ ys) rp
      (.production .Statement a α ls))) path cfg tail =
      .ok (.body (loopBody (.while test.code yes.code) yes.variables)) := by
  let children := one kw lp (.production .Expression us σ ys) rp (.production .Statement a α ls)
  have valid : accepted r opts cfg (.production .WhileStatement ts ρ children) = .ok () := by
    simp [accepted,validStatementNode,StatementErrors.direct,StatementErrors.checkIteration,
      Node.symbol,children,one,Node.children,l]
    rfl
  have parts : pieces r opts .WhileStatement children path cfg tail =
      .ok [.word (Node.terminal kw).text,.word (Node.terminal lp).text,.expr test,
        .word (Node.terminal rp).text,.body yes] := by
    have guard : Tail.child .WhileStatement children 2 = false := rfl
    have arm : Tail.child .WhileStatement children 4 = true := rfl
    unfold children one at guard arm ⊢
    unfold compile at good inner
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,Nat.reduceAdd,guard,arm,Bool.and_true,Bool.true_and,Bool.and_false,Bool.false_and,good,inner]
    rfl
  rw [compile_loop (.inl rfl) valid parts];rfl

theorem post
    (l : isLabelledFunction (.production .Statement a α ls) = false)
    (good : compile r opts (.production .Expression us σ ys) (4::path) cfg false = .ok (.expr test))
    (inner : compile r opts (.production .Statement a α ls) (1::path) cfg tail = .ok (.body yes)) :
    compile r opts (.production .DoWhileStatement ts ρ (after dk (.production .Statement a α ls)
      kw lp (.production .Expression us σ ys) rp semi)) path cfg tail =
      .ok (.body (loopBody (.doWhile yes.code test.code) yes.variables)) := by
  let children := after dk (.production .Statement a α ls) kw lp (.production .Expression us σ ys) rp semi
  have valid : accepted r opts cfg (.production .DoWhileStatement ts ρ children) = .ok () := by
    simp [accepted,validStatementNode,StatementErrors.direct,StatementErrors.checkIteration,
      Node.symbol,children,after,Node.children,l]
    rfl
  have parts : pieces r opts .DoWhileStatement children path cfg tail =
      .ok [.word (Node.terminal dk).text,.body yes,.word (Node.terminal kw).text,
        .word (Node.terminal lp).text,.expr test,.word (Node.terminal rp).text,
        .word (Node.terminal semi).text] := by
    have guard : Tail.child .DoWhileStatement children 4 = false := rfl
    have arm : Tail.child .DoWhileStatement children 1 = true := rfl
    unfold children after at guard arm ⊢
    unfold compile at good inner
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,Nat.reduceAdd,guard,arm,Bool.and_true,Bool.true_and,Bool.and_false,Bool.false_and,good,inner]
    rfl
  rw [compile_loop (.inr (.inl rfl)) valid parts];rfl

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Iteration
