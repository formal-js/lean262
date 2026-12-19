module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Statements
public import Ecma262.Runtime.StatementAudit.Conditional.Arms

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow
open Grammar ScriptSyntax LoopAudit FunctionBody Declarations
open StatementAudit.Blocks (Normal lex vars result legacy)
open StatementAudit.Conditional (one two)
open Iteration (after)
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {ctx : Context} {root x y : Node} {ts us vs ws a b kw lp rp sep it br dk semi : Grammar.Stream}
  {ρ σ τ υ α β φ κ : Env} {xs ys zs ls rs : List Node} {path : List Nat} {tail allow inner : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p q : ScriptBody}
  {k j : NT} {test : Syntax.Expr}

namespace Web
open StatementAudit.Conditional (Permitted syntheticBody contribution)

def piece (ctx : Context) (x : Node) (path : List Nat) (tail : Bool) : Syntax.Translation Piece := do
  let part ← compile ctx.realm ctx.opts x path ctx.cfg tail
  ScriptSyntax.ifArm ctx.cfg (some x) part

structure Arm (ctx : Context) (allow : Bool) (x : Node) (path : List Nat) (tail : Bool)
    (p : ScriptBody) : Prop where
  run : piece ctx x path tail = .ok (.body p)
  source : ∃ ds, contribution x = .ok (.same {variables := ds}) ∧
    namesOf ds = .ok (p.variables.flatMap IR.VarDecl.names)
  vars : blockVars p = p.variables
  clear : allow = false → p.freeBreak = false ∧ p.freeContinue = false

def Ready (ctx : Context) (allow : Bool) (x : Node) (path : List Nat) (tail : Bool) :=
  ∃ p, Arm ctx allow x path tail p

theorem standard (run : Branch ctx allow (.production .Statement ts ρ xs) path tail) :
    Ready ctx allow (.production .Statement ts ρ xs) path tail := by
  obtain ⟨p,done,exp⟩ := run
  obtain ⟨ds,sc,names⟩ := exp.source
  refine ⟨p,?_,⟨ds,?_,names⟩,exp.vars,exp.clear⟩
  · rw [piece,done]; rfl
  · simp only [contribution,Node.symbol,beq_self_eq_true,ite_true,sc]
    rfl

theorem synthetic {name : JSString} {create : _} (legal : Permitted ctx.cfg)
    (code : compile ctx.realm ctx.opts (.production .FunctionDeclaration ts ρ xs) path ctx.cfg tail =
      .ok (.body p))
    (vars : p.variables = [.function name create]) (br : p.freeBreak = false) (ct : p.freeContinue = false) :
    Ready ctx allow (.production .FunctionDeclaration ts ρ xs) path tail := by
  let b := syntheticBody p
  have no : b.variables = [] := by
    simp [b,syntheticBody,blockVars,ScriptBody.list,vars]
  refine ⟨b,?_,⟨[],rfl,by rw [no]; rfl⟩,by unfold blockVars; rw [no]; rfl,fun _ => ?_⟩
  · rw [piece,code]
    unfold Permitted at legal
    simp only [Bind.bind,Except.bind,ScriptSyntax.ifArm,Option.any,Node.symbol,beq_self_eq_true,
      Bool.false_eq_true,ite_false,ite_true,legal,block_legacy]
    rfl
  · simp [b,syntheticBody,ScriptBody.nested,ScriptBody.list,br,ct]

end Web
end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow
