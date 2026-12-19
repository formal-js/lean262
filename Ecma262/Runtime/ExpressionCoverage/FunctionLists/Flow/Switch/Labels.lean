module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch.Syntax

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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

open StatementAudit.Conditional (one two)
open Jumps (Safe)
variable {inside : Bool} {a b : Grammar.Stream} {α β : Env} {ls rs : List Node}

/-- Preserve the switch context through conditionals, including a
cleared pending label set. Continue never gains a target here. -/
def Inner (inside : Bool) (x : Node) :=
  ∀ (q : Labels.Check) (l : Labels.Context), l.inSwitch = true →
    (inside = true → l.inIteration = true) → Labels.inspect q x l = false

theorem Inner.next (h : Inner inside x) (q : Labels.Check) (l : Labels.Context)
    (act : l.inSwitch = true) (ready : inside = true → l.inIteration = true) :
    Labels.inspect q x (Labels.clearPending q l) = false := by
  apply h <;> cases q <;> assumption

theorem one_closed
    (left : isLabelledFunction (.production .Statement a α xs) = false)
    (ih : Inner inside (.production .Statement a α xs)) :
    Inner inside (.production .Statement vs τ [.production .IfStatement ts ρ
      (one kw lp (.production .Expression us σ ys) rp (.production .Statement a α xs))]) := by
  intro q l act enabled
  have clear : Labels.illegalBody q (.production .IfStatement ts ρ
      (one kw lp (.production .Expression us σ ys) rp (.production .Statement a α xs))) = false := by
    cases q <;> first | rfl | simp [Labels.illegalBody,one,Node.children,Node.symbol,left]
  change ((if Labels.illegalBody q _ then true else
    (Labels.inspect q (.production .Statement a α xs) (Labels.clearPending q l) || false)) || false) = false
  rw [clear,ih.next q l act enabled];rfl

theorem two_closed
    (left : isLabelledFunction (.production .Statement a α xs) = false)
    (right : isLabelledFunction (.production .Statement b β zs) = false)
    (ih : Inner inside (.production .Statement a α xs))
    (jh : Inner inside (.production .Statement b β zs)) :
    Inner inside (.production .Statement vs τ [.production .IfStatement ts ρ
      (two kw lp (.production .Expression us σ ys) rp (.production .Statement a α xs)
        sep (.production .Statement b β zs))]) := by
  intro q l act enabled
  have clear : Labels.illegalBody q (.production .IfStatement ts ρ
      (two kw lp (.production .Expression us σ ys) rp (.production .Statement a α xs)
        sep (.production .Statement b β zs))) = false := by
    cases q <;> first | rfl | simp [Labels.illegalBody,two,Node.children,Node.symbol,left,right]
  change ((if Labels.illegalBody q _ then true else
    (Labels.inspect q (.production .Statement a α xs) (Labels.clearPending q l) ||
     (Labels.inspect q (.production .Statement b β zs) (Labels.clearPending q l) || false))) || false) = false
  rw [clear,ih.next q l act enabled,jh.next q l act enabled];rfl
theorem commands {x : Node} (yes : command x = true)
    (ih : Supply (Inner allow) x) : Inner allow x := by
  rw [command.eq_def] at yes
  split at yes <;> subst_vars
  · intro q l switch _
    cases q <;> first | rfl | change ((true && !l.inIteration && !l.inSwitch) || false) = false; simp [switch]
  · have off := (Bool.and_eq_true_iff.mp yes).1
    have clear := (Bool.and_eq_true_iff.mp yes).2
    simp only [Bool.not_eq_true'] at off clear
    intro q l act active
    apply ih _ _ q l act active
    rw [targets.eq_def]
    simp only [off,Bool.false_eq_true,ite_false,ite_true,clear,and_self]
    exact List.mem_singleton_self _
  · contradiction

private theorem element (yes : item (fun _ => false) x = true)
    (ih : Supply (Inner allow) x) : Inner allow x := by
  unfold item at yes
  split at yes
  · intro q l active loop
    change (Labels.inspect q _ l || false) = false
    rw [commands (by simpa using yes) (ih.down rfl (.head _)) q l active loop]
    rfl
  · intro _ _ _ _; rfl
  · contradiction

private theorem sequence {x : Node} (yes : rows (fun _ => false) x = true)
    (ih : Supply (Inner allow) x) : Inner allow x := by
  rw [rows.eq_def] at yes
  split at yes <;> subst_vars
  · intro q l act loop
    change (Labels.inspect q _ l || false) = false
    rw [(element yes (ih.down rfl (.head _))) q l act loop]
    rfl
  · intro q l act loop
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
    change (Labels.inspect q _ (Labels.clearPending q l) || (Labels.inspect q _ (Labels.clearPending q l) || false)) = false
    rw [(sequence a (ih.down rfl (.head _))).next q l act loop,
        (element b (ih.down rfl (.tail _ (.head _)))).next q l act loop]
    rfl
  · contradiction
termination_by sizeOf x
decreasing_by all_goals subst_vars; simp; omega

private theorem selected (yes : caseTest (fun _ => false) x = true)
    (ih : Supply (Inner allow) x) : Inner allow x := by
  rw [caseTest.eq_def] at yes
  split at yes <;> subst_vars
  · intro q l act loop
    rfl
  · intro q l act loop
    change (false || (false || (false || (Labels.inspect q _ (Labels.clearPending q l) || false)))) = false
    rw [(sequence yes (ih.down rfl (.tail _ (.tail _ (.tail _ (.head _)))))).next q l act loop]
    rfl
  · contradiction

private theorem fallback (yes : defaultTest (fun _ => false) x = true)
    (ih : Supply (Inner allow) x) : Inner allow x := by
  rw [defaultTest.eq_def] at yes
  split at yes <;> subst_vars
  · intro q l act loop
    rfl
  · intro q l act loop
    change (false || (false || (Labels.inspect q _ (Labels.clearPending q l) || false))) = false
    rw [(sequence yes (ih.down rfl (.tail _ (.tail _ (.head _))))).next q l act loop]
    rfl
  · contradiction

private theorem series {x : Node} (yes : clausesTest (fun _ => false) x = true)
    (ih : Supply (Inner allow) x) : Inner allow x := by
  rw [clausesTest.eq_def] at yes
  split at yes <;> subst_vars
  · intro q l act loop
    change (Labels.inspect q _ l || false) = false
    rw [(selected yes (ih.down rfl (.head _))) q l act loop]
    rfl
  · intro q l act loop
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
    change (Labels.inspect q _ (Labels.clearPending q l) || (Labels.inspect q _ (Labels.clearPending q l) || false)) = false
    rw [(series a (ih.down rfl (.head _))).next q l act loop,
        (selected b (ih.down rfl (.tail _ (.head _)))).next q l act loop]
    rfl
  · contradiction
termination_by sizeOf x
decreasing_by all_goals subst_vars; simp; omega

private theorem blockSafe (yes : blockTest (fun _ => false) x = true)
    (ih : Supply (Inner allow) x) : Inner allow x := by
  rw [blockTest.eq_def] at yes
  split at yes <;> subst_vars
  · intro q l act loop
    rfl
  · intro q l act loop
    change (false || (Labels.inspect q _ l || (false || false))) = false
    rw [(series yes (ih.down rfl (.tail _ (.head _)))) q l act loop]
    rfl
  · intro q l act loop
    change (false || (Labels.inspect q _ (Labels.clearPending q l) || (false || false))) = false
    rw [(fallback yes (ih.down rfl (.tail _ (.head _)))).next q l act loop]
    rfl
  · intro q l act loop
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
    change (false || (Labels.inspect q _ (Labels.clearPending q l) || (Labels.inspect q _ (Labels.clearPending q l) || (false || false)))) = false
    rw [(fallback a (ih.down rfl (.tail _ (.head _)))).next q l act loop,
        (series b (ih.down rfl (.tail _ (.tail _ (.head _))))).next q l act loop]
    rfl
  · intro q l act loop
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
    change (false || (Labels.inspect q _ (Labels.clearPending q l) || (Labels.inspect q _ (Labels.clearPending q l) || (false || false)))) = false
    rw [(series a (ih.down rfl (.tail _ (.head _)))).next q l act loop,
        (fallback b (ih.down rfl (.tail _ (.tail _ (.head _))))).next q l act loop]
    rfl
  · intro q l act loop
    simp only [Bool.and_eq_true] at yes
    obtain ⟨⟨a,b⟩,c⟩ := yes
    change (false || (Labels.inspect q _ (Labels.clearPending q l) || (Labels.inspect q _ (Labels.clearPending q l) || (Labels.inspect q _ (Labels.clearPending q l) || (false || false))))) = false
    rw [(series a (ih.down rfl (.tail _ (.head _)))).next q l act loop,
        (fallback b (ih.down rfl (.tail _ (.tail _ (.head _))))).next q l act loop,
        (series c (ih.down rfl (.tail _ (.tail _ (.tail _ (.head _)))))).next q l act loop]
    rfl
  · contradiction

theorem safeInner (yes : test (fun _ => false) false x = true) (ih : ∀ y ∈ branches x, Inner allow y) : Safe allow x := by
  unfold test at yes
  split at yes
  · rename_i ts ρ us σ vs τ kw lp ws υ xs rp span env ys
    let sw := Node.production .SwitchStatement vs τ
      [.terminal kw,.terminal lp,.production .Expression ws υ xs,.terminal rp,.production .CaseBlock span env ys]
    have children : Supply (Inner allow) sw := ih
    have h := blockSafe (Bool.and_eq_true_iff.mp yes).2
      (children.down rfl (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    intro q l active
    have pass := h q {Labels.clearPending q l with inSwitch := true} rfl (by cases q <;> exact active)
    cases q <;>
      change (((false || (false || (false || (false || (Labels.inspect _ _ _ || false))))) || false) || false) = false <;>
      rw [pass] <;> rfl
  · contradiction

theorem safe (yes : test (fun _ => false) false x = true) (ih : ∀ y ∈ branches x, Safe allow y) : Safe allow x :=
  safeInner yes fun y m q l _ h => ih y m q l h

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch
