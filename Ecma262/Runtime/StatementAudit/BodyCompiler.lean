module

public import Ecma262.Runtime.StatementAudit.BodyLayout

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Bodies
open Grammar ScriptSyntax LoopAudit SourceCode Declarations

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {cfg : Config} {k : NT} {ρ : Env}
  {ts kw lp rp w semi : Grammar.Stream} {path : List Nat} {x body : Node}
  {test : Syntax.Expr} {part : ScriptBody}

/-- The body of a loop may have unlabelled break and continue. They
are consumed by the loop. A with statement propagates both flags. -/
def lowered (k : NT) (test : Syntax.Expr) (part : ScriptBody) :=
  match k with
  | .WhileStatement => loopBody (.while test.code part.code) part.variables
  | .DoWhileStatement => loopBody (.doWhile part.code test.code) part.variables
  | _ => part.nested (.with test.code part.code)

theorem compile_pre (kind : k = .WhileStatement ∨ k = .WithStatement)
    (valid : accepted r opts cfg
      (.production k ts ρ [.terminal kw,.terminal lp,x,.terminal rp,body]) = .ok ())
    (expr : compile r opts x (2::path) cfg false = .ok (.expr test))
    (stmt : compile r opts body (4::path) cfg false = .ok (.body part)) :
    compile r opts (.production k ts ρ [.terminal kw,.terminal lp,x,.terminal rp,body])
        path cfg false = .ok (.body (lowered k test part)) := by
  have parts : pieces r opts k [.terminal kw,.terminal lp,x,.terminal rp,body] path cfg false =
      .ok [.word (Node.terminal kw).text,.word (Node.terminal lp).text,.expr test,
        .word (Node.terminal rp).text,.body part] := by
    unfold compile at expr stmt
    rcases kind with rfl|rfl <;>
      simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
        List.mapM_nil,Bool.false_and,Bool.and_false,Nat.reduceAdd,expr,stmt] <;> rfl
  rcases kind with rfl|rfl
  · exact compile_loop (.inl rfl) valid parts
  · have lax : cfg.strict = false := by
      cases strict : cfg.strict
      · rfl
      · simp [accepted,validStatementNode,Node.symbol,strict] at valid
    unfold accepted at valid
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [valid]; whnf; arg 2
      change pieces r opts .WithStatement [.terminal kw,.terminal lp,x,.terminal rp,body] path cfg false
      rw [parts]
    cases cfg
    cases lax
    rfl

theorem compile_post (valid : accepted r opts cfg
      (.production .DoWhileStatement ts ρ
       [.terminal kw,body,.terminal w,.terminal lp,x,.terminal rp,.terminal semi]) = .ok ())
    (expr : compile r opts x (4::path) cfg false = .ok (.expr test))
    (stmt : compile r opts body (1::path) cfg false = .ok (.body part)) :
    compile r opts (.production .DoWhileStatement ts ρ
      [.terminal kw,body,.terminal w,.terminal lp,x,.terminal rp,.terminal semi]) path cfg false =
      .ok (.body (lowered .DoWhileStatement test part)) := by
  have parts : pieces r opts .DoWhileStatement
      [.terminal kw,body,.terminal w,.terminal lp,x,.terminal rp,.terminal semi] path cfg false =
      .ok [.word (Node.terminal kw).text,.body part,.word (Node.terminal w).text,
        .word (Node.terminal lp).text,.expr test,.word (Node.terminal rp).text,
        .word (Node.terminal semi).text] := by
    unfold compile at expr stmt
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
        List.mapM_nil,Bool.false_and,Bool.and_false,Nat.reduceAdd,expr,stmt]
    rfl
  exact compile_loop (.inr (.inl rfl)) valid parts

end Ecma262.Runtime.StatementAudit.Bodies
