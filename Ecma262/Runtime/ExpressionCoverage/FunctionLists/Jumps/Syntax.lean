module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Iteration

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Jumps
open Grammar ScriptSyntax LoopAudit FunctionBody Declarations
open Iteration (after)
open StatementAudit.Conditional (one two)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000


/-- A loop supplies the target for unlabelled break and continue. An
if statement passes its enclosing loop context to either arm. -/
def arm (inside : Bool) : Node → Bool
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,l@(.production .Statement ..)]] =>
    arm inside l
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,l@(.production .Statement ..),
        .terminal _,r@(.production .Statement ..)]] =>
    arm inside l && arm inside r
  | .production .Statement _ _ [.production .BreakableStatement _ _ [.production .IterationStatement _ _
      [.production .WhileStatement _ _ [.terminal _,.terminal _,.production .Expression ..,
        .terminal _,s@(.production .Statement ..)]]]] => arm true s
  | .production .Statement _ _ [.production .BreakableStatement _ _ [.production .IterationStatement _ _
      [.production .DoWhileStatement _ _ [.terminal _,s@(.production .Statement ..),.terminal _,
        .terminal _,.production .Expression ..,.terminal _,.terminal _]]]] => arm true s
  | .production .Statement _ _ [.production .BreakStatement _ _ [.terminal _,.terminal _]]
  | .production .Statement _ _ [.production .ContinueStatement _ _ [.terminal _,.terminal _]] => inside
  | x => Conditions.arm x

def item : Node → Bool
  | .production .StatementListItem _ _ [stmt@(.production .Statement ..)] => arm false stmt
  | _ => false

inductive Arm : Bool → Node → Prop where
  | past (old : Conditions.Arm x) : Arm enabled x
  | stop : Arm true (.production .Statement vs τ
      [.production .BreakStatement ts ρ [.terminal kw,.terminal semi]])
  | skip : Arm true (.production .Statement vs τ
      [.production .ContinueStatement ts ρ [.terminal kw,.terminal semi]])
  | single (yes : Arm enabled (.production .Statement a α ls)) :
      Arm enabled (.production .Statement vs τ [.production .IfStatement ts ρ
        (one kw lp (.production .Expression us σ ys) rp (.production .Statement a α ls))])
  | double (yes : Arm enabled (.production .Statement a α ls)) (no : Arm enabled (.production .Statement b β rs)) :
      Arm enabled (.production .Statement vs τ [.production .IfStatement ts ρ
        (two kw lp (.production .Expression us σ ys) rp (.production .Statement a α ls)
          sep (.production .Statement b β rs))])
  | pre (inner : Arm true (.production .Statement a α ls)) :
      Arm enabled (.production .Statement vs τ [.production .BreakableStatement br φ [.production .IterationStatement it κ
        [.production .WhileStatement ts ρ
          (one kw lp (.production .Expression us σ ys) rp (.production .Statement a α ls))]]])
  | post (inner : Arm true (.production .Statement a α ls)) :
      Arm enabled (.production .Statement vs τ [.production .BreakableStatement br φ [.production .IterationStatement it κ
        [.production .DoWhileStatement ts ρ
          (after dk (.production .Statement a α ls) kw lp (.production .Expression us σ ys) rp semi)]]])

variable {inside : Bool} {ctx : Context} {root x y z : Node} {ts us vs a b kw lp rp sep it br dk semi : Grammar.Stream}
    {ρ σ τ α β φ κ : Env} {xs ys zs : List Node} {k : NT} {path : List Nat} {tail : Bool}
    {r : Realm} {cfg : Config} {opts : Options} {yes no : ScriptBody} {test : Syntax.Expr}

theorem arm_of_test {inside : Bool} {x : Node} (h : arm inside x = true) : Arm inside x := by
  rw [arm.eq_def] at h
  split at h
  · exact .single (arm_of_test h)
  · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    exact .double (arm_of_test l) (arm_of_test r)
  · exact .pre (arm_of_test h)
  · exact .post (arm_of_test h)
  · subst inside; exact .stop
  · subst inside; exact .skip
  · exact .past (Conditions.arm_of_test h)
termination_by sizeOf x
decreasing_by all_goals subst_vars; simp <;> omega

theorem Arm.notLabelled (p : Arm inside x) : isLabelledFunction x = false := by
  cases p with
  | past old => exact old.notLabelled
  | stop | skip | single | double | pre | post => rfl

private def variablesOf (sc : Declarations.Result) : Declarations.Result := do
  return .same (← sc).normal.onlyVars

private def combine (a b : Declarations.Result) : Declarations.Result := do
  return (← a).append (← b)

theorem Arm.empty (p : Arm inside x) : scopes x = .ok (.same {}) := by
  induction p with
  | past old => exact old.empty
  | stop | skip => rfl
  | single _ ih | pre _ ih | post _ ih =>
    change variablesOf (variablesOf (scopes _)) = _
    rw [ih];rfl
  | double _ _ ih jh =>
    change variablesOf (combine (variablesOf (scopes _)) (variablesOf (scopes _))) = _
    rw [ih,jh];rfl


end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Jumps
