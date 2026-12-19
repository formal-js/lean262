module

public import Ecma262.Runtime.StatementAudit.Conditional.Arms

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Conditional
open Grammar ScriptSyntax LoopAudit SourceCode Declarations

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {cfg : Config}
    {ts us kw op cl sep : Grammar.Stream} {ρ σ : Env} {xs ys : List Node} {path : List Nat}
    {a b : Node} {yes no : ScriptBody} {test : Syntax.Expr}

def one (kw op : Grammar.Stream) (x : Node) (cl : Grammar.Stream) (a : Node) :=
  [Node.terminal kw,.terminal op,x,.terminal cl,a]
def two (kw op : Grammar.Stream) (x : Node) (cl : Grammar.Stream) (a : Node)
    (sep : Grammar.Stream) (b : Node) :=
  [Node.terminal kw,.terminal op,x,.terminal cl,a,.terminal sep,b]

theorem compiled
    (valid : accepted r opts cfg (.production .IfStatement ts ρ xs) = .ok ())
    (parts : pieces r opts .IfStatement xs path cfg false = .ok (.word w :: ps)) :
    compile r opts (.production .IfStatement ts ρ xs) path cfg false =
      ScriptSyntax.production r cfg opts .IfStatement (.word w :: ps) := by
  unfold accepted at valid
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [valid]; whnf; arg 2
    change pieces r opts .IfStatement xs path cfg false
    rw [parts]
  rfl

private theorem lower (x : Node) (path : List Nat) (r : Realm) (cfg : Config) (opts : Options) :
    (do let p ← x.fold (compileNode r opts) path cfg false
        ScriptSyntax.ifArm cfg (some x) p) = lowered r opts cfg x path := rfl

private theorem expression
    (good : compile r opts (.production .Expression us σ ys) path cfg false = .ok (.expr test)) :
    lowered r opts cfg (.production .Expression us σ ys) path = .ok (.expr test) := by
  rw [lowered,good];rfl

theorem compileOne
    (valid : accepted r opts cfg (.production .IfStatement ts ρ
      (one kw op (.production .Expression us σ ys) cl a)) = .ok ())
    (good : compile r opts (.production .Expression us σ ys) (2::path) cfg false = .ok (.expr test))
    (left : lowered r opts cfg a (4::path) = .ok (.body yes)) :
    compile r opts (.production .IfStatement ts ρ (one kw op (.production .Expression us σ ys) cl a))
        path cfg false = .ok (.body (yes.nested (.ifThen test.code yes.code))) := by
  have parts : pieces r opts .IfStatement (one kw op (.production .Expression us σ ys) cl a)
      path cfg false = .ok [.word (Node.terminal kw).text,.word (Node.terminal op).text,
        .expr test,.word (Node.terminal cl).text,.body yes] := by
    simp only [pieces,one,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,Bool.false_and,Bool.and_false,beq_self_eq_true,ite_true,List.getElem?_cons_zero,
      List.getElem?_cons_succ,lower,expression good,left]
    rfl
  rw [compiled valid parts]
  rfl


theorem compileTwo
    (valid : accepted r opts cfg (.production .IfStatement ts ρ
      (two kw op (.production .Expression us σ ys) cl a sep b)) = .ok ())
    (good : compile r opts (.production .Expression us σ ys) (2::path) cfg false = .ok (.expr test))
    (left : lowered r opts cfg a (4::path) = .ok (.body yes))
    (right : lowered r opts cfg b (6::path) = .ok (.body no)) :
    compile r opts (.production .IfStatement ts ρ (two kw op (.production .Expression us σ ys) cl a sep b))
        path cfg false = .ok (.body ((ScriptBody.list [yes,no]).nested
          (.ifElse test.code yes.code no.code))) := by
  have parts : pieces r opts .IfStatement (two kw op (.production .Expression us σ ys) cl a sep b)
      path cfg false = .ok [.word (Node.terminal kw).text,.word (Node.terminal op).text,
        .expr test,.word (Node.terminal cl).text,.body yes,.word (Node.terminal sep).text,.body no] := by
    simp only [pieces,two,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,Bool.false_and,Bool.and_false,beq_self_eq_true,ite_true,List.getElem?_cons_zero,
      List.getElem?_cons_succ,lower,expression good,left,right]
    rfl
  rw [compiled valid parts]
  rfl

theorem namesOne (left : Done r opts cfg a path yes vs) :
    namesOnly (.production .IfStatement ts ρ (one kw op (.production .Expression us σ ys) cl a)) vs := by
  have eq := left.scope
  cases left.arm <;> exact eq

theorem namesTwo (left : Done r opts cfg a path yes vs) (right : Done r opts cfg b site no ws) :
    namesOnly (.production .IfStatement ts ρ
      (two kw op (.production .Expression us σ ys) cl a sep b)) (vs ++ ws) := by
  have combine : (do return (← contribution a).append (← contribution b) : Declarations.Result) =
      .ok (.same {variables := vs ++ ws}) := by
    rw [left.scope,right.scope];rfl
  cases left.arm <;> cases right.arm <;> exact combine

theorem flags (left : Done r opts cfg a path yes vs) (right : Done r opts cfg b site no ws)
    (run : IR.Stmt) :
    let body := (ScriptBody.list [yes,no]).nested run
    namesOf (vs ++ ws) = .ok (body.variables.flatMap IR.VarDecl.names) ∧
    body.freeBreak = false ∧ body.freeContinue = false := by
  simp only [ScriptBody.nested,ScriptBody.list,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.flatMap_append,List.any_cons,List.any_nil,left.noBreak,left.noContinue,
    right.noBreak,right.noContinue,Bool.or_false,Bool.and_false,and_true]
  exact names_append left.names right.names

end Ecma262.Runtime.StatementAudit.Conditional
