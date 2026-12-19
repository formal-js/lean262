module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch.Labels

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch
open Grammar ScriptSyntax LoopAudit Declarations
open StaticSeries (Site)
open StatementAudit.Blocks (Normal lex vars)

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {ctx : Context} {root x y z : Node} {ts us vs ws kw lp rp sep semi : Grammar.Stream}
  {ρ σ τ υ : Env} {xs ys zs : List Node} {path : List Nat} {tail allow : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p q : ScriptBody}
  {k j : NT}

open Jumps (expression wrap child_valid)

def Child (ctx : Context) (root : Node) (allow : Bool) (y : Node) : Prop :=
  Within root y → Valid ctx y → ∀ path tail, Branch ctx allow y path tail

/-- A switch absorbs unlabelled break. Continue is exported to the
enclosing loop context, which a conditional must pass to each arm. -/
def Part (ctx : Context) (allow : Bool) (x : Node) (path : List Nat) (tail : Bool) :=
  ∃ p, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.body p) ∧ Exports true x p ∧
    (allow = false → p.freeContinue = false)

def Nested (ctx : Context) (root : Node) (allow : Bool) (y : Node) : Prop :=
  Within root y → Valid ctx y → ∀ path tail, Part ctx allow y path tail

theorem fromBranch (h : Branch ctx allow x path tail) : Part ctx allow x path tail := by
  obtain ⟨p,run,h⟩ := h
  exact ⟨p,run,⟨h.source,h.lex,h.localScope,h.noResource,h.vars,by simp⟩,fun no => (h.clear no).2⟩

theorem nestedPart {x : Node} (_s : ParameterOperands.Supply ctx root)
    (loc : Within root x) (valid : Valid ctx x) (yes : command x = true)
    (ih : Supply (Nested ctx root allow) x) (path : List Nat) (tail : Bool) :
    Part ctx allow x path tail := by
  rw [command.eq_def] at yes
  split at yes <;> subst_vars
  · exact ⟨_,Jumps.stop_code,⟨⟨[],rfl,rfl⟩,rfl,rfl,rfl,rfl,by simp⟩,fun _ => rfl⟩
  · have off := (Bool.and_eq_true_iff.mp yes).1
    have clear := (Bool.and_eq_true_iff.mp yes).2
    simp only [Bool.not_eq_true'] at off clear
    exact ih _ (by
      rw [targets.eq_def]
      simp only [off,Bool.false_eq_true,ite_false,ite_true,clear,and_self]
      exact List.mem_singleton_self _) loc valid path tail
  · contradiction

theorem part (s : ParameterOperands.Supply ctx root)
    (loc : Within root x) (valid : Valid ctx x) (yes : command x = true)
    (ih : Supply (Child ctx root allow) x) (path : List Nat) (tail : Bool) :
    Part ctx allow x path tail :=
  nestedPart s loc valid yes
    (fun y m pos v i t => fromBranch (ih y m pos v i t)) path tail

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch
