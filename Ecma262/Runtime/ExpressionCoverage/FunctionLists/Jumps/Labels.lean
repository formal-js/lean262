module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Jumps.Syntax

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Jumps
open Grammar ScriptSyntax LoopAudit FunctionBody Declarations
open Iteration (after)
open StatementAudit.Conditional (one two)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {inside : Bool} {ctx : Context} {root x y z : Node} {ts us vs a b kw lp rp sep it br dk semi : Grammar.Stream}
    {ρ σ τ α β φ κ : Env} {xs ys zs : List Node} {k : NT} {path : List Nat} {tail : Bool}
    {r : Realm} {cfg : Config} {opts : Options} {yes no : ScriptBody} {test : Syntax.Expr}

/-- When the arm was allowed to use a loop's jump targets, its caller
must already have set the nesting flag before checking the subtree. -/
def Safe (inside : Bool) (x : Node) :=
  ∀ (q : Labels.Check) (l : Labels.Context), (inside = true → l.inIteration = true) →
    Labels.inspect q x l = false

theorem one_closed
    (left : isLabelledFunction (.production .Statement a α xs) = false)
    (ih : Safe inside (.production .Statement a α xs)) :
    Safe inside (.production .Statement vs τ [.production .IfStatement ts ρ
      (one kw lp (.production .Expression us σ ys) rp (.production .Statement a α xs))]) := by
  intro q l enabled
  have next : inside = true → (Labels.clearPending q l).inIteration = true := by
    cases q <;> exact enabled
  have clear : Labels.illegalBody q (.production .IfStatement ts ρ
      (one kw lp (.production .Expression us σ ys) rp (.production .Statement a α xs))) = false := by
    cases q <;> first | rfl | simp [Labels.illegalBody,one,Node.children,Node.symbol,left]
  change ((if Labels.illegalBody q _ then true else
    (Labels.inspect q (.production .Statement a α xs) (Labels.clearPending q l) || false)) || false) = false
  rw [clear,ih _ _ next];rfl

theorem two_closed
    (left : isLabelledFunction (.production .Statement a α xs) = false)
    (right : isLabelledFunction (.production .Statement b β zs) = false)
    (ih : Safe inside (.production .Statement a α xs))
    (jh : Safe inside (.production .Statement b β zs)) :
    Safe inside (.production .Statement vs τ [.production .IfStatement ts ρ
      (two kw lp (.production .Expression us σ ys) rp (.production .Statement a α xs)
        sep (.production .Statement b β zs))]) := by
  intro q l enabled
  have next : inside = true → (Labels.clearPending q l).inIteration = true := by
    cases q <;> exact enabled
  have clear : Labels.illegalBody q (.production .IfStatement ts ρ
      (two kw lp (.production .Expression us σ ys) rp (.production .Statement a α xs)
        sep (.production .Statement b β zs))) = false := by
    cases q <;> first | rfl | simp [Labels.illegalBody,two,Node.children,Node.symbol,left,right]
  change ((if Labels.illegalBody q _ then true else
    (Labels.inspect q (.production .Statement a α xs) (Labels.clearPending q l) ||
     (Labels.inspect q (.production .Statement b β zs) (Labels.clearPending q l) || false))) || false) = false
  rw [clear,ih _ _ next,jh _ _ next];rfl


theorem loop_closed (ok : Safe true x) :
    ∀ q l, Labels.inspect q (.production .Statement vs τ [.production .BreakableStatement br φ
      [.production .IterationStatement it κ [x]]]) l = false := by
  intro q l
  cases q <;> first
  | change (((Labels.inspect _ x {l with inIteration := true} || false) || false) || false) = false
    rw [ok _ _ (fun _ => rfl)];rfl
  | change (((Labels.inspect .continues x
      {l with inIteration := true, labels := [], iterations := l.iterations ++ l.labels} ||
      false) || false) || false) = false
    rw [ok _ _ (fun _ => rfl)];rfl

theorem pre_closed
    (left : isLabelledFunction (.production .Statement a α xs) = false)
    (ih : Safe true (.production .Statement a α xs)) :
    Safe true (.production .WhileStatement ts ρ
      (one kw lp (.production .Expression us σ ys) rp (.production .Statement a α xs))) := by
  intro q l enabled
  have next : true = true → (Labels.clearPending q l).inIteration = true := by
    cases q <;> exact enabled
  have clear : Labels.illegalBody q (.production .WhileStatement ts ρ
      (one kw lp (.production .Expression us σ ys) rp (.production .Statement a α xs))) = false := by
    cases q <;> first | rfl | simp [Labels.illegalBody,one,Node.children,Node.symbol,left]
  change (if Labels.illegalBody q _ then true else
    (Labels.inspect q (.production .Statement a α xs) (Labels.clearPending q l) || false)) = false
  rw [clear,ih _ _ next];rfl

theorem post_closed
    (left : isLabelledFunction (.production .Statement a α xs) = false)
    (ih : Safe true (.production .Statement a α xs)) :
    Safe true (.production .DoWhileStatement ts ρ
      (after dk (.production .Statement a α xs) kw lp (.production .Expression us σ ys) rp semi)) := by
  intro q l enabled
  have next : true = true → (Labels.clearPending q l).inIteration = true := by
    cases q <;> exact enabled
  have clear : Labels.illegalBody q (.production .DoWhileStatement ts ρ
      (after dk (.production .Statement a α xs) kw lp (.production .Expression us σ ys) rp semi)) = false := by
    cases q <;> first | rfl | simp [Labels.illegalBody,after,Node.children,Node.symbol,left]
  change (if Labels.illegalBody q _ then true else
    (Labels.inspect q (.production .Statement a α xs) (Labels.clearPending q l) || false)) = false
  rw [clear,ih _ _ next];rfl


theorem Arm.closed (p : Arm inside x) : Safe inside x := by
  induction p with
  | past old => exact fun q l _ => old.closed q l
  | stop =>
    intro q l enabled
    cases q <;> first | rfl | skip
    change ((!l.inIteration && !l.inSwitch) || false) = false
    rw [enabled rfl];rfl
  | skip =>
    intro q l enabled
    cases q <;> first | rfl | skip
    change (!l.inIteration || false) = false
    rw [enabled rfl];rfl
  | single yes ih => exact one_closed yes.notLabelled ih
  | double yes no ih jh => exact two_closed yes.notLabelled no.notLabelled ih jh
  | pre inner ih => exact fun q l _ => loop_closed (pre_closed inner.notLabelled ih) q l
  | post inner ih => exact fun q l _ => loop_closed (post_closed inner.notLabelled ih) q l

theorem item_closed (yes : item x = true) : ∀ q l, Labels.inspect q x l = false := by
  unfold item at yes
  split at yes
  · intro q l
    change (Labels.inspect q _ l || false) = false
    rw [(arm_of_test yes).closed q l (by intro;contradiction)];rfl
  · contradiction

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Jumps
