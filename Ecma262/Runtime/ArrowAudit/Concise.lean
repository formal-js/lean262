module

public import Ecma262.Runtime.ArrowAudit.Errors
public import Ecma262.Runtime.ReferenceRecords.Access

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrowAudit
open Grammar ScriptSyntax ReferenceRecords
open ParameterAudit (Frame)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat}
    {nt : NT} {tree head params body : Node} {tail : Bool} {ts es l u : Stream} {ρ σ : Env}
    {f : Frame} {e : Syntax.Expr} {async : Bool}

def returning (e : Syntax.Expr) : ScriptBody :=
  {code := .return e.code}

private def children (r : Realm) (opts : Options) (cfg : Config) (path : List Nat)
    (nt : NT) (xs : List Node) (tail : Bool) : Syntax.Translation (List Piece) :=
  (Node.foldChildren (compileNode r opts) xs).zipIdx.mapM fun (g,i) => do
    let part ← g (i::path) cfg (Tail.child nt xs i && tail)
    if nt == .IfStatement then ifArm cfg xs[i]? part else pure part

private theorem single {child : Node} {p : Piece}
    (goal : nt ∈ [NT.ConciseBody,.AsyncConciseBody,.ExpressionBody])
    (sub : child.fold (compileNode r opts) (0::path) cfg (Tail.child nt [child] 0 && tail) = .ok p) :
    (Node.production nt ts ρ [child]).fold (compileNode r opts) path cfg tail =
      production r cfg opts nt [p] := by
  have ok : children r opts cfg path nt [child] tail = .ok [p] := by
    have other : (nt == .IfStatement) = false := by
      simp [List.mem_cons] at goal
      rcases goal with rfl|rfl|rfl <;> rfl
    unfold children
    rw [Node.foldChildren,List.zipIdx_cons,List.mapM_cons]
    simp only [sub,other]
    rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at goal
  rcases goal with rfl|rfl|rfl
  all_goals
    conv =>
      lhs; rw [Node.fold]; delta compileNode; whnf; arg 2
      change children r opts cfg path _ [child] tail
      rw [ok]
    rfl

def expression (async : Bool) (ts : Stream) (ρ : Env) (es : Stream) (σ : Env) (f : Frame) : Node :=
  .production (bodyGoal async) ts ρ [.production .ExpressionBody es σ [f.node .AssignmentExpression]]

def block (async : Bool) (ts : Stream) (ρ : Env) (l : Stream) (f : Frame) (u : Stream) : Node :=
  .production (bodyGoal async) ts ρ [.terminal l,f.node (blockGoal async),.terminal u]

theorem expression_compiles (done : fullyRefined (expression async ts ρ es σ f))
    (sub : (f.node .AssignmentExpression).fold (compileNode r opts) (0::0::path) cfg
      (cfg.strict && !async) = .ok (.expr e)) :
    translateBody r cfg opts (expression async ts ρ es σ f) path = .ok (.body (returning e)) := by
  rw [translateBody,ready done]
  unfold expression
  simp only [Bool.not_true,Bool.false_eq_true,ite_false]
  cases async
  all_goals
    erw [single (by decide) (p := .body (returning e)) _]
    · rfl
    erw [single (by decide) (p := .expr e) _]
    · rfl
    simpa [bodyGoal,Tail.functionRoot,Tail.child,Node.symbol] using sub

private theorem brace_children {child : Node} {code : ScriptBody}
    (other : (nt == .IfStatement) = false)
    (sub : child.fold (compileNode r opts) (1::path) cfg
        (Tail.child nt [.terminal l,child,.terminal u] 1 && tail) = .ok (.body code)) :
    children r opts cfg path nt [.terminal l,child,.terminal u] tail =
      .ok [.word (spelling l),.body code,.word (spelling u)] := by
  have term (ts : Stream) (path : List Nat) (t : Bool) :
      (Node.terminal ts).fold (compileNode r opts) path cfg t = .ok (.word (spelling ts)) := rfl
  unfold children
  simp only [Node.foldChildren,List.zipIdx_cons,List.mapM_cons,term,sub,other]
  rfl

private theorem brace_step {child : Node} {code : ScriptBody}
    (goal : nt = .ConciseBody ∨ nt = .AsyncConciseBody)
    (sub : child.fold (compileNode r opts) (1::path) cfg
        (Tail.child nt [.terminal l,child,.terminal u] 1 && tail) = .ok (.body code)) :
    (Node.production nt ts ρ [.terminal l,child,.terminal u]).fold (compileNode r opts) path cfg tail =
      .ok (.body code) := by
  have ok := brace_children (by rcases goal with rfl|rfl <;> rfl) sub
  rcases goal with rfl|rfl
  all_goals
    conv =>
      lhs; rw [Node.fold]; delta compileNode; whnf; arg 2
      change children r opts cfg path _ [.terminal l,child,.terminal u] tail
      rw [ok]
    rfl

theorem block_compiles (done : fullyRefined (block async ts ρ l f u))
    (sub : (f.node (blockGoal async)).fold (compileNode r opts) (1::path) cfg
      (cfg.strict && !async) = .ok (.body code)) :
    translateBody r cfg opts (block async ts ρ l f u) path = .ok (.body code) := by
  rw [translateBody,ready done]
  unfold block
  simp only [Bool.not_true,Bool.false_eq_true,ite_false]
  apply brace_step (by cases async <;> simp [bodyGoal])
  cases async <;>
    simpa [bodyGoal,blockGoal,Tail.functionRoot,Tail.child,Frame.node,Node.symbol] using sub

theorem expression_scopes (async : Bool) (ts : Stream) (ρ : Env) (es : Stream) (σ : Env) (f : Frame) :
    let tree := expression async ts ρ es σ f
    hasUseStrictDirective tree = false ∧ lexicallyDeclaredNames tree = .ok [] ∧
      varDeclaredNames tree = .ok [] ∧ lexicallyScopedDeclarations tree = .ok [] ∧
      varScopedDeclarations tree = .ok [] := by
  cases async <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem expression_sites (cfg : Config) (opts : Options) (path : List Nat) :
    withLegacySites cfg opts (expression async ts ρ es σ f) path (returning e) =
      .ok (returning e) := by
  unfold withLegacySites
  split
  · rfl
  · cases async <;> cases flag : cfg.annexB <;> rfl

theorem returned {δ : Dispatch} :
    run δ ((returning e).run r) =
      followed (evaluateValue δ r (e.eval r)) (fun x => success (.returnValue x)) := by
  simp only [returning,ScriptBody.run,IR.Stmt.denote,IR.Expr.denote_code,returnStatement,Bind.bind,pure,
    run_bind,run_eval,run_done]

end Ecma262.Runtime.ArrowAudit
