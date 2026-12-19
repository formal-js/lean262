module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch.Commands
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Web.Conditional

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


namespace SwitchNested
open StatementAudit.Conditional (contribution)

def SafeArm (ctx : Context) (allow : Bool) (x : Node) (path : List Nat) (tail : Bool) : Prop :=
  ∃ b, Web.Arm ctx true x path (tail && (x.symbol == some .Statement)) b ∧
    (allow = false → b.freeContinue = false)

theorem armFunction
    (h : Web.Ready ctx false x path (tail && (x.symbol == some .Statement))) :
    SafeArm ctx allow x path tail := by
  obtain ⟨_,a⟩ := h
  exact ⟨_,⟨a.run,a.source,a.vars,by simp⟩,fun _ => (a.clear rfl).2⟩

theorem armStatement
    (h : Switch.Part ctx allow (.production .Statement ts ρ xs) path tail) :
    SafeArm ctx allow (.production .Statement ts ρ xs) path tail := by
  obtain ⟨p,done,exp,ct⟩ := h
  obtain ⟨ds,sc,names⟩ := exp.source
  refine ⟨p,⟨?_,⟨ds,?_,names⟩,exp.vars,exp.clear⟩,ct⟩
  · simp only [Node.symbol,beq_self_eq_true,Bool.and_true,Bool.true_and]
    rw [Web.piece,done];rfl
  · simp only [contribution,Node.symbol,beq_self_eq_true,ite_true,sc]
    rfl

theorem conditional (ok : accepted ctx.realm ctx.opts ctx.cfg (.production .IfStatement ts ρ
      (two kw lp (.production .Expression us σ ys) rp x sep y)) = .ok ())
    (sc : scopes (.production .Statement vs τ [.production .IfStatement ts ρ
      (two kw lp (.production .Expression us σ ys) rp x sep y)]) =
        only (both (contribution x) (contribution y)))
    (good : compile ctx.realm ctx.opts (.production .Expression us σ ys) (2::0::path) ctx.cfg false = .ok (.expr test))
    (left : SafeArm ctx allow x (4::0::path) tail) (right : SafeArm ctx allow y (6::0::path) tail) :
    Switch.Part ctx allow (.production .Statement vs τ [.production .IfStatement ts ρ
      (two kw lp (.production .Expression us σ ys) rp x sep y)]) path tail := by
  obtain ⟨p,l,ct⟩ := left
  obtain ⟨q,r,rt⟩ := right
  obtain ⟨run,exp⟩ := Web.assemble ok sc good l r
  refine ⟨_,run,exp,?_⟩
  intro off
  simp [ScriptBody.nested,ScriptBody.list,ct off,rt off]

end SwitchNested
end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow
