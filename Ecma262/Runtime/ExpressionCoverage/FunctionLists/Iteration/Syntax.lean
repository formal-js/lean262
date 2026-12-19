module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Family

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Iteration
open Grammar ScriptSyntax LoopAudit FunctionBody Declarations
open StatementAudit.Conditional (one two)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000


def after (dk : Grammar.Stream) (s : Node) (kw lp : Grammar.Stream) (e : Node) (rp semi : Grammar.Stream) :=
  [Node.terminal dk,s,.terminal kw,.terminal lp,e,.terminal rp,.terminal semi]

/-- Follow only statement children. Conditions, return operands and
yield expressions are handled at their own positions by expression coverage. -/
def arm : Node → Bool
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,l@(.production .Statement ..)]] =>
    arm l
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,l@(.production .Statement ..),
        .terminal _,r@(.production .Statement ..)]] =>
    arm l && arm r
  | .production .Statement _ _ [.production .BreakableStatement _ _ [.production .IterationStatement _ _
      [.production .WhileStatement _ _ [.terminal _,.terminal _,.production .Expression ..,
        .terminal _,s@(.production .Statement ..)]]]] => arm s
  | .production .Statement _ _ [.production .BreakableStatement _ _ [.production .IterationStatement _ _
      [.production .DoWhileStatement _ _ [.terminal _,s@(.production .Statement ..),.terminal _,
        .terminal _,.production .Expression ..,.terminal _,.terminal _]]]] => arm s
  | x => Conditions.arm x

def item : Node → Bool
  | .production .StatementListItem _ _ [stmt@(.production .Statement ..)] => arm stmt
  | _ => false

inductive Arm : Node → Prop where
  | past (old : Conditions.Arm x) : Arm x
  | single (yes : Arm (.production .Statement a α ls)) :
      Arm (.production .Statement vs τ [.production .IfStatement ts ρ
        (one kw lp (.production .Expression us σ ys) rp (.production .Statement a α ls))])
  | double (yes : Arm (.production .Statement a α ls)) (no : Arm (.production .Statement b β rs)) :
      Arm (.production .Statement vs τ [.production .IfStatement ts ρ
        (two kw lp (.production .Expression us σ ys) rp (.production .Statement a α ls)
          sep (.production .Statement b β rs))])
  | pre (inner : Arm (.production .Statement a α ls)) :
      Arm (.production .Statement vs τ [.production .BreakableStatement br φ [.production .IterationStatement it κ
        [.production .WhileStatement ts ρ
          (one kw lp (.production .Expression us σ ys) rp (.production .Statement a α ls))]]])
  | post (inner : Arm (.production .Statement a α ls)) :
      Arm (.production .Statement vs τ [.production .BreakableStatement br φ [.production .IterationStatement it κ
        [.production .DoWhileStatement ts ρ
          (after dk (.production .Statement a α ls) kw lp (.production .Expression us σ ys) rp semi)]]])

variable {ctx : Context} {root x y z : Node} {ts us vs a b kw lp rp sep it br dk semi : Grammar.Stream}
    {ρ σ τ α β φ κ : Env} {xs ys zs : List Node} {k : NT} {path : List Nat} {tail : Bool}
    {r : Realm} {cfg : Config} {opts : Options} {yes no : ScriptBody} {test : Syntax.Expr}

theorem arm_of_test {x : Node} (h : arm x = true) : Arm x := by
  rw [arm.eq_def] at h
  split at h
  · exact .single (arm_of_test h)
  · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    exact .double (arm_of_test l) (arm_of_test r)
  · exact .pre (arm_of_test h)
  · exact .post (arm_of_test h)
  · exact .past (Conditions.arm_of_test h)
termination_by sizeOf x
decreasing_by all_goals subst_vars; simp <;> omega

theorem Arm.notLabelled (p : Arm x) : isLabelledFunction x = false := by
  cases p with
  | past old => exact old.notLabelled
  | single | double | pre | post => rfl

private def variablesOf (sc : Declarations.Result) : Declarations.Result := do
  return .same (← sc).normal.onlyVars

private def combine (a b : Declarations.Result) : Declarations.Result := do
  return (← a).append (← b)

theorem Arm.empty (p : Arm x) : scopes x = .ok (.same {}) := by
  induction p with
  | past old => exact old.empty
  | single _ ih | pre _ ih | post _ ih =>
    change variablesOf (variablesOf (scopes _)) = _
    rw [ih];rfl
  | double _ _ ih jh =>
    change variablesOf (combine (variablesOf (scopes _)) (variablesOf (scopes _))) = _
    rw [ih,jh];rfl


private theorem loop_closed (ok : ∀ q l, Labels.inspect q x l = false) :
    ∀ q l, Labels.inspect q (.production .Statement vs τ [.production .BreakableStatement br φ
      [.production .IterationStatement it κ [x]]]) l = false := by
  intro q l
  cases q <;> first
  | change (((Labels.inspect _ x {l with inIteration := true} || false) || false) || false) = false
    rw [ok];rfl
  | change (((Labels.inspect .continues x
      {l with inIteration := true, labels := [], iterations := l.iterations ++ l.labels} ||
      false) || false) || false) = false
    rw [ok];rfl

private theorem pre_closed
    (left : isLabelledFunction (.production .Statement a α xs) = false)
    (ih : ∀ q l, Labels.inspect q (.production .Statement a α xs) l = false) :
    ∀ q l, Labels.inspect q (.production .WhileStatement ts ρ
      (one kw lp (.production .Expression us σ ys) rp (.production .Statement a α xs))) l = false := by
  intro q l
  have clear : Labels.illegalBody q (.production .WhileStatement ts ρ
      (one kw lp (.production .Expression us σ ys) rp (.production .Statement a α xs))) = false := by
    cases q <;> first | rfl | simp [Labels.illegalBody,one,Node.children,Node.symbol,left]
  change (if Labels.illegalBody q _ then true else
    (Labels.inspect q (.production .Statement a α xs) (Labels.clearPending q l) || false)) = false
  rw [clear,ih];rfl

private theorem post_closed
    (left : isLabelledFunction (.production .Statement a α xs) = false)
    (ih : ∀ q l, Labels.inspect q (.production .Statement a α xs) l = false) :
    ∀ q l, Labels.inspect q (.production .DoWhileStatement ts ρ
      (after dk (.production .Statement a α xs) kw lp (.production .Expression us σ ys) rp semi)) l = false := by
  intro q l
  have clear : Labels.illegalBody q (.production .DoWhileStatement ts ρ
      (after dk (.production .Statement a α xs) kw lp (.production .Expression us σ ys) rp semi)) = false := by
    cases q <;> first | rfl | simp [Labels.illegalBody,after,Node.children,Node.symbol,left]
  change (if Labels.illegalBody q _ then true else
    (Labels.inspect q (.production .Statement a α xs) (Labels.clearPending q l) || false)) = false
  rw [clear,ih];rfl

theorem Arm.closed (p : Arm x) : ∀ q l, Labels.inspect q x l = false := by
  induction p with
  | past old => exact old.closed
  | single yes ih => exact Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions.one_closed yes.notLabelled ih
  | double yes no ih jh => exact Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions.two_closed yes.notLabelled no.notLabelled ih jh
  | pre inner ih => exact loop_closed (pre_closed inner.notLabelled ih)
  | post inner ih => exact loop_closed (post_closed inner.notLabelled ih)

theorem item_closed (yes : item x = true) : ∀ q l, Labels.inspect q x l = false := by
  unfold item at yes
  split at yes
  · intro q l
    change (Labels.inspect q _ l || false) = false
    rw [(arm_of_test yes).closed];rfl
  · contradiction

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Iteration
