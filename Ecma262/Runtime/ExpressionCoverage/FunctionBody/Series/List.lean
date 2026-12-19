module

public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series.Item
public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series.Static
public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Compiler
public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series.Syntax

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series
open Grammar ScriptSyntax LoopAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {k : NT} {x y : Node} {path : List Nat} {tail : Bool}
  {ts : Grammar.Stream} {ρ : Env} {xs : List Node} {bs : List ScriptBody} {b : ScriptBody}

def pack (s : IR.Stmt) : ScriptBody := {code := s}

theorem more (prior : compile ctx.realm ctx.opts x (0::path) ctx.cfg
      (Tail.child .StatementList [x,y] 0 && tail) = .ok (.items bs))
    (last : compile ctx.realm ctx.opts y (1::path) ctx.cfg
      (Tail.child .StatementList [x,y] 1 && tail) = .ok (.body b)) :
    compile ctx.realm ctx.opts (.production .StatementList ts ρ [x,y]) path ctx.cfg tail =
      .ok (.items (bs ++ [b])) := by
  have parts : pieces ctx.realm ctx.opts .StatementList [x,y] path ctx.cfg tail =
      .ok [.items bs,.body b] := by
    unfold compile at prior last
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,Nat.reduceAdd,prior,last]
    rfl
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces ctx.realm ctx.opts .StatementList [x,y] path ctx.cfg tail
    rw [parts]
  rfl

theorem list_fields (runs : List IR.Stmt) :
    let b := ScriptBody.list (runs.map pack)
    b.lexical = [] ∧ b.variables = [] ∧ b.usingDecl = false ∧
      b.freeBreak = false ∧ b.freeContinue = false ∧ b.code = .sequence runs := by
  simp [ScriptBody.list,pack,List.flatMap_map,Function.comp_def]

def Children (ctx : Context) (x : Node) :=
  ∀ y, Below x y → Input ctx .Expression y → Typed ctx y

theorem Children.down (h : Children ctx x) (mem : y ∈ x.children) : Children ctx y :=
  fun _ below => h _ ((child mem).position.below below)

private theorem input_item (p : Input ctx .StatementList (.production .StatementList ts ρ xs))
    (mem : y ∈ xs) (test : item y = true) : Input ctx .StatementListItem y := by
  unfold item at test
  split at test <;> first | contradiction | exact sub p (by decide) mem

private theorem input_list (p : Input ctx .StatementList (.production .StatementList ts ρ xs))
    (mem : y ∈ xs) (test : items y = true) : Input ctx .StatementList y := by
  fun_induction items y <;> first | contradiction | exact sub p (by decide) mem

/-- The indices record the actual compiler address and inherited tail
flag for each direct item. The order includes unreachable suffixes. -/
inductive Order (ctx : Context) : Node → List Nat → Bool → List IR.Stmt → Prop
  | first {ts ρ last path tail run} (one : compile ctx.realm ctx.opts last (0::path) ctx.cfg
      (Tail.child .StatementList [last] 0 && tail) = .ok (.body (pack run))) :
      Order ctx (.production .StatementList ts ρ [last]) path tail [run]
  | append {ts ρ first last path tail runs run}
      (prior : Order ctx first (0::path) (Tail.child .StatementList [first,last] 0 && tail) runs)
      (one : compile ctx.realm ctx.opts last (1::path) ctx.cfg
        (Tail.child .StatementList [first,last] 1 && tail) = .ok (.body (pack run))) :
      Order ctx (.production .StatementList ts ρ [first,last]) path tail (runs ++ [run])

theorem Order.compiled {runs : List IR.Stmt} (h : Order ctx x path tail runs) :
    compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.items (runs.map pack)) := by
  induction h with
  | first one => exact pass .list one
  | append prior one ih =>
    rw [List.map_append]
    exact more (ctx := ctx) ih one

theorem order (p : Input ctx .StatementList x) (test : items x = true)
    (expr : Children ctx x) (path : List Nat) (tail : Bool) :
    ∃ runs, Order ctx x path tail runs := by
  fun_induction items x generalizing path tail
  · rename_i ts ρ last
    obtain ⟨run,h⟩ := item_compiled (input_item p (.head _) test) test (expr.down (.head _))
      (0::path) (Tail.child .StatementList [last] 0 && tail)
    exact ⟨[run],.first h⟩
  · rename_i ts ρ first last ih
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨runs,h⟩ := ih (input_list p (.head _) a) a (expr.down (.head _))
      (0::path) (Tail.child .StatementList [first,last] 0 && tail)
    obtain ⟨run,g⟩ := item_compiled (input_item p (.tail _ (.head _)) b) b
      (expr.down (.tail _ (.head _))) (1::path) (Tail.child .StatementList [first,last] 1 && tail)
    exact ⟨_,.append h g⟩
  · contradiction

theorem list_compiled (p : Input ctx .StatementList x) (test : items x = true)
    (expr : Children ctx x) (path : List Nat) (tail : Bool) :
    ∃ runs : List IR.Stmt, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.items (runs.map pack)) := by
  obtain ⟨_,h⟩ := order p test expr path tail
  exact ⟨_,h.compiled⟩

end Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series
