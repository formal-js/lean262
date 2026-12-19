module

public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Grammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionBody
open Grammar ScriptSyntax LoopAudit
open StatementAudit.Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {k : NT} {ctx : Context} {ts kw endT : Grammar.Stream} {ρ : Env} {xs : List Node}
  {r : Realm} {cfg : Config} {opts : Options} {path : List Nat} {tail : Bool}
  {x : Node} {a b : Piece} {e : Syntax.Expr} {body : ScriptBody}

inductive Pass : NT → Piece → Piece → Prop where
  | stmt : Pass .Statement (.body s) (.body s)
  | item : Pass .StatementListItem (.body s) (.body s)
  | list : Pass .StatementList (.body s) (.items [s])
  | statements : Pass .FunctionStatementList (.items items) (.body (.list items))
  | fn : Pass .FunctionBody (.body s) (.body s)
  | async : Pass .AsyncFunctionBody (.body s) (.body s)
  | gen : Pass .GeneratorBody (.body s) (.body s)
  | asyncGen : Pass .AsyncGeneratorBody (.body s) (.body s)

theorem pass (kind : Pass k a b)
    (child : compile r opts x (0::path) cfg (Tail.child k [x] 0 && tail) = .ok a) :
    compile r opts (.production k ts ρ [x]) path cfg tail = .ok b := by
  have parts : pieces r opts k [x] path cfg tail = .ok [a] := by
    unfold compile at child
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,child]
    cases kind <;> rfl
  cases kind
  all_goals
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
      change pieces r opts _ [x] path cfg tail
      rw [parts]
    rfl

def returned (env : Env) (e : Syntax.Expr) : ScriptBody :=
  {code := if env .Yield && env .Await then .returnAwait e.code else .return e.code}

theorem bare_statement :
    compile r opts (.production .ReturnStatement ts ρ [.terminal kw,.terminal endT]) path cfg tail =
      .ok (.body {code := .returnEmpty}) := by
  cases flag : ρ .Yield && ρ .Await
  all_goals
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; rw [flag]
    rfl

theorem value_statement {us : Grammar.Stream} {σ : Env} (expr :
    compile r opts (.production .Expression us σ xs) (1::path) cfg tail = .ok (.expr e)) :
    compile r opts (.production .ReturnStatement ts ρ
      [.terminal kw,.production .Expression us σ xs,.terminal endT]) path cfg tail =
      .ok (.body (returned ρ e)) := by
  have parts : pieces r opts .ReturnStatement
      [.terminal kw,.production .Expression us σ xs,.terminal endT] path cfg tail =
      .ok [.word (Node.terminal kw).text,.expr e,.word (Node.terminal endT).text] := by
    have pos : Tail.child .ReturnStatement
        [.terminal kw,.production .Expression us σ xs,.terminal endT] 1 = true := rfl
    unfold compile at expr
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,Nat.reduceAdd,pos,Bool.and_true,Bool.true_and,expr]
    rfl
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces r opts .ReturnStatement [.terminal kw,.production .Expression us σ xs,.terminal endT] path cfg tail
    rw [parts]
  conv => lhs; whnf
  unfold returned
  cases flag : (ρ .Yield && ρ .Await) <;> rfl

namespace Spine

def returnPath (path : List Nat) : List Nat := 0::0::0::0::0::path
def exprPath (path : List Nat) : List Nat := 1 :: returnPath path

private theorem lift (d : Spine) (args : List Node)
    (h : compile r opts (d.ret.node .ReturnStatement args) (returnPath path) cfg tail =
      .ok (.body body)) :
    compile r opts (d.node args) path cfg tail = .ok (.body (.list [body])) := by
  cases tail
  all_goals
    apply pass .fn
    apply pass .statements
    apply pass .list
    apply pass .item
    apply pass .stmt
    exact h

theorem compile_bare (d : Spine) :
    compile r opts d.bare path cfg tail =
      .ok (.body (.list [{code := .returnEmpty}])) :=
  d.lift _ bare_statement

/-- A sole return passes the function body's tail bit unchanged through
the statement list and the expression slot. Awaiting the return value
itself is specific to a grammar environment with both flags set. -/
theorem compile_value (d : Spine)
    (expr : compile r opts (.production .Expression ts ρ xs) (exprPath path) cfg tail = .ok (.expr e)) :
    compile r opts (d.value (.production .Expression ts ρ xs)) path cfg tail =
      .ok (.body (.list [returned d.ret.env e])) :=
  d.lift _ (value_statement expr)

end Spine

/-- Async and generator body wrappers stop the tail query before
visiting the underlying FunctionBody, even if the caller supplied true. -/
theorem compile_wrapper (m : k ∈ wrappers)
    (child : compile r opts x (0::path) cfg false = .ok (.body body)) :
    compile r opts (.production k ts ρ [x]) path cfg tail = .ok (.body body) := by
  simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · cases tail <;> exact pass .gen child
  · cases tail <;> exact pass .async child
  · cases tail <;> exact pass .asyncGen child

end Ecma262.Runtime.ExpressionCoverage.FunctionBody
