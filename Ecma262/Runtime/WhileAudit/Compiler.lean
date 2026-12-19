module

public import Ecma262.Runtime.WhileAudit.Grammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.WhileAudit
open Grammar ScriptSyntax LoopAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {p : Phase} {tree test stmt : Node} {r : Realm} {cfg : Config}
    {opts : Options} {path : List Nat} {tail : Bool} {e : Syntax.Expr} {s : ScriptBody}

theorem Layout.check (layout : Layout p tree test stmt) :
    accepted r opts cfg tree = if isLabelledFunction stmt then .error .syntaxError else .ok () := by
  cases layout <;> rfl

theorem Layout.rejected (layout : Layout p tree test stmt) (bad : isLabelledFunction stmt = true) :
    compile r opts tree path cfg tail = .error .syntaxError := by
  have failed : accepted r opts cfg tree = .error .syntaxError := by rw [layout.check,bad]; rfl
  cases layout
  · exact compile_error (.inl rfl) failed
  · exact compile_error (.inr (.inl rfl)) failed

/-- At the parent's actual position, the body inherits the enclosing
tail flag. The test does not, even for a tail-position loop. -/
structure Children (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (tail : Bool)
    (p : Phase) (test stmt : Node) (e : Syntax.Expr) (s : ScriptBody) : Prop where
  expression : compile r opts test (p.testIndex :: path) cfg false = .ok (.expr e)
  statement : compile r opts stmt (p.bodyIndex :: path) cfg tail = .ok (.body s)

theorem Layout.compile (layout : Layout p tree test stmt) (legal : isLabelledFunction stmt = false)
    (inputs : Children r opts cfg path tail p test stmt e s) :
    LoopAudit.compile r opts tree path cfg tail =
      .ok (.body (loopBody (loopCode e.code s.code p) s.variables)) := by
  have ok : accepted r opts cfg tree = .ok () := by rw [layout.check,legal];rfl
  have exprFlag : Tail.child p.goal tree.children p.testIndex = false := by cases layout <;> rfl
  have bodyFlag : Tail.child p.goal tree.children p.bodyIndex = true := by cases layout <;> rfl
  obtain ⟨expr,body⟩ := inputs
  cases layout with
  | pre kw lp rp =>
    apply compile_while ok
    unfold LoopAudit.compile at expr body
    simp only [Phase.testIndex,Phase.bodyIndex,Phase.goal,Node.children] at expr body exprFlag bodyFlag
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.mapM_cons,Ecma262.Runtime.ScriptSyntax.fold_terminal,
      kw,lp,rp,expr,body,exprFlag,bodyFlag,Bool.and_false,Bool.false_and,Bool.and_true,Bool.true_and,Nat.reduceAdd]
    rfl
  | post start kw lp rp semi =>
    apply compile_do ok
    unfold LoopAudit.compile at expr body
    simp only [Phase.testIndex,Phase.bodyIndex,Phase.goal,Node.children] at expr body exprFlag bodyFlag
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.mapM_cons,Ecma262.Runtime.ScriptSyntax.fold_terminal,
      start,kw,lp,rp,semi,expr,body,exprFlag,bodyFlag,Bool.and_false,Bool.false_and,Bool.and_true,Bool.true_and,Nat.reduceAdd]
    rfl

end Ecma262.Runtime.WhileAudit
