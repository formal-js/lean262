module

public import Ecma262.Runtime.StatementAudit.Immediate

@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar ScriptSyntax LoopAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {cfg c : Config} {nt k : NT}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node} {s : Site} {path : List Nat}
  {x : Node}

/-- The only nonterminal children of these four kinds of statements
are expressions. Their input path includes the throw keyword, if any. -/
def ChildrenReady (r : Realm) (opts : Options) (cfg : Config) (xs : List Node) (path : List Nat) :=
  ∀ i y, xs[i]? = some y → y.symbol = some .Expression →
    ∃ e, compile r opts y (i::path) cfg false = .ok (.expr e)

def plain (code : IR.Stmt) : ScriptBody := {code}

inductive Action (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) :
    NT → List Node → IR.Stmt → Prop where
  | empty : Action r opts cfg path .EmptyStatement [.terminal t] .empty
  | debugger : Action r opts cfg path .DebuggerStatement [.terminal kw,.terminal t] .debugger
  | expr (compiled : compile r opts y (0::path) cfg false = .ok (.expr e)) :
      Action r opts cfg path .ExpressionStatement [y,.terminal t] (.expression e.code)
  | thrown (compiled : compile r opts y (1::path) cfg false = .ok (.expr e)) :
      Action r opts cfg path .ThrowStatement [.terminal kw,y,.terminal t] (.throw e.code)

theorem Simple.action (p : Simple nt xs) (ready : ChildrenReady r opts cfg xs path) :
    ∃ a, Action r opts cfg path nt xs a := by
  cases p with
  | empty => exact ⟨_,.empty⟩
  | debugger => exact ⟨_,.debugger⟩
  | expression =>
    obtain ⟨e,good⟩ := ready 0 _ rfl rfl
    exact ⟨_,.expr good⟩
  | thrown =>
    obtain ⟨e,good⟩ := ready 1 _ rfl rfl
    exact ⟨_,.thrown good⟩

theorem Action.compiled (p : Action r opts cfg path nt xs a) :
    compile r opts (.production nt ts ρ xs) path cfg false = .ok (.body (plain a)) := by
  cases p with
  | empty | debugger => rfl
  | @expr y e t good =>
    have parts : pieces r opts .ExpressionStatement [y,.terminal t] path cfg false =
        .ok [.expr e,.word (Node.terminal t).text] := by
      unfold compile at good
      simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
        List.mapM_nil,Bool.false_and,Bool.and_false,good]
      rfl
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
      change pieces r opts .ExpressionStatement [y,.terminal t] path cfg false
      rw [parts]
    rfl
  | @thrown y e kw t good =>
    have parts : pieces r opts .ThrowStatement [.terminal kw,y,.terminal t] path cfg false =
        .ok [.word (Node.terminal kw).text,.expr e,.word (Node.terminal t).text] := by
      unfold compile at good
      simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
        List.mapM_nil,Bool.false_and,Bool.and_false,show 0+1 = (1:Nat) from rfl,good]
      rfl
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
      change pieces r opts .ThrowStatement [.terminal kw,y,.terminal t] path cfg false
      rw [parts]
    rfl

end Ecma262.Runtime.StatementAudit
