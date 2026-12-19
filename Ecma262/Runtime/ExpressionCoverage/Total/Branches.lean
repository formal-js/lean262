module

public import Ecma262.Runtime.ExpressionCoverage.Total.Hoist

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total.Branches
open Grammar FunctionLists
open Nested (Site)
open StatementAudit.Conditional (Arm Form)
open Flow.SwitchNested (Query All)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : Context} {x y : Node} {l : Labels.Context}
    {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node} {P : Node → Prop}

private theorem clear (site : Site ctx (.production .IfStatement us σ ys))
    (tag : x.symbol = some .Statement) (mem : x ∈ ys) :
    isLabelledFunction x = false := by
  obtain ⟨_,_,_,_,ok,found,mode,same⟩ := site
  obtain ⟨q,check,_⟩ := Flow.validation_at ok found mode same (.self _)
  have safe : ys.any (fun n => n.symbol == some .Statement && isLabelledFunction n) = false := by
    cases bad : ys.any (fun n => n.symbol == some .Statement && isLabelledFunction n)
    · rfl
    · simp only [LoopAudit.accepted,validStatementNode,
        show (Node.production .IfStatement us σ ys).symbol = some .IfStatement from rfl,
        Node.children,bad,ite_true] at check
      split at check <;> contradiction
  simpa [tag] using List.any_eq_false.mp safe x mem

private theorem nested
    (safe : Labels.inspect .nesting (.production .Statement ts ρ [.production .IfStatement us σ ys]) l = false)
    (mem : x ∈ ys) : Labels.inspect .nesting x l = false := by
  have sub := (Bool.or_eq_false_iff.mp safe).1
  change (Node.foldChildren _ ys).any (fun f : Labels.Context → Bool => f l) = false at sub
  rw [Supplemental.fold_children,List.any_map] at sub
  exact Bool.eq_false_iff.mpr (List.any_eq_false.mp sub x mem)

/-- Syntax acceptance allows Annex B direct functions only through the
separate function arm. A statement arm cannot be a labelled function,
and its jump nesting context is the original conditional's context. -/
private def Ready (P : Node → Prop) : Node → Prop
  | x@(.production .Statement ..) => P x
  | x@(.production .FunctionDeclaration ..) => Nested.eligible x = true
  | _ => False

private theorem prepared
    (site : Site ctx (.production .Statement ts ρ [.production .IfStatement us σ ys]))
    (safe : Labels.inspect .nesting (.production .Statement ts ρ [.production .IfStatement us σ ys]) l = false)
    (ih : ∀ {a α zs},
      Below (.production .Statement ts ρ [.production .IfStatement us σ ys]) (.production .Statement a α zs) →
      Labels.inspect .nesting (.production .Statement a α zs) l = false →
      isLabelledFunction (.production .Statement a α zs) = false →
      P (.production .Statement a α zs)) :
    Form ys ∧ ∀ {x}, Arm x → x ∈ ys → Ready P x := by
  have pos : Within (.production .Statement ts ρ [.production .IfStatement us σ ys])
      (.production .IfStatement us σ ys) := ⟨[0],rfl⟩
  have inner := site.down pos
  obtain ⟨_,gen⟩ := generated inner
  refine ⟨StatementAudit.Conditional.form (Hoist.layout gen rfl (by decide)),?_⟩
  intro x shape mem
  cases shape with
  | statement => exact ih (pos.child mem) (nested safe mem) (clear inner rfl mem)
  | function => exact Hoist.directHeader inner (.inl rfl) mem


private theorem tree_of_arms (shape : Form ys)
    (arms : ∀ {x}, Arm x → x ∈ ys → Ready (fun x =>
      Flow.treeUsing Nested.eligible true l.inIteration x = true) x) :
    Flow.treeUsing Nested.eligible true l.inIteration
      (.production .Statement ts ρ [.production .IfStatement us σ ys]) = true := by
  cases shape with
  | one a =>
    have left := arms a (by simp)
    cases a <;> rw [Flow.treeUsing] <;> exact left
  | two a b =>
    have left := arms a (by simp)
    have right := arms b (by simp)
    cases a <;> cases b <;> rw [Flow.treeUsing]
    · exact Bool.and_eq_true_iff.mpr ⟨left,right⟩
    · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,right⟩,left⟩
    · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,left⟩,right⟩
    · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,left⟩,right⟩

theorem tree
    (site : Site ctx (.production .Statement ts ρ [.production .IfStatement us σ ys]))
    (safe : Labels.inspect .nesting (.production .Statement ts ρ [.production .IfStatement us σ ys]) l = false)
    (off : l.inSwitch = false)
    (ih : ∀ {a α zs} {q : Labels.Context},
      Below (.production .Statement ts ρ [.production .IfStatement us σ ys]) (.production .Statement a α zs) →
      Labels.inspect .nesting (.production .Statement a α zs) q = false →
      q.inSwitch = false → isLabelledFunction (.production .Statement a α zs) = false →
      Flow.treeUsing Nested.eligible true q.inIteration (.production .Statement a α zs) = true) :
    Flow.treeUsing Nested.eligible true l.inIteration
      (.production .Statement ts ρ [.production .IfStatement us σ ys]) = true := by
  obtain ⟨form,arms⟩ := prepared (P := fun x => Flow.treeUsing Nested.eligible true l.inIteration x = true)
    site safe (fun sub jump => ih sub jump off)
  exact tree_of_arms form arms

private theorem both {u v : Query} (left : All P u) (right : All P v) : All P (u.pair v) := by
  refine ⟨Bool.and_eq_true_iff.mpr ⟨left.1,right.1⟩,?_⟩
  intro y mem
  exact (List.mem_append.mp mem).elim (left.2 y) (right.2 y)

private theorem checked {b : Bool} (yes : b = true) : All P (.check b) :=
  ⟨yes,fun _ m => nomatch m⟩

open Flow.SwitchNested in
private theorem expand_of_arms (shape : Form ys)
    (arms : ∀ {x}, Arm x → x ∈ ys → Ready (fun x => All P (expand Nested.eligible true x)) x) :
    All P (expand Nested.eligible true
      (.production .Statement ts ρ [.production .IfStatement us σ ys])) := by
  cases shape with
  | one a =>
    have left := arms a (by simp)
    cases a <;> rw [expand]
    · exact left
    · exact checked (Bool.and_eq_true_iff.mpr ⟨rfl,left⟩)
  | two a b =>
    have left := arms a (by simp)
    have right := arms b (by simp)
    cases a <;> cases b <;> rw [expand]
    · exact both left right
    · exact both (checked (Bool.and_eq_true_iff.mpr ⟨rfl,right⟩)) left
    · exact both (checked (Bool.and_eq_true_iff.mpr ⟨rfl,left⟩)) right
    · exact checked (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,left⟩,right⟩)

/-- Expansion retains the same nesting context in both branches.
The condition on deferred children is arbitrary, so it can express
the conjunction of nesting safety and non-labelled status. -/
theorem expand (P : Node → Prop)
    (site : Site ctx (.production .Statement ts ρ [.production .IfStatement us σ ys]))
    (safe : Labels.inspect .nesting (.production .Statement ts ρ [.production .IfStatement us σ ys]) l = false)
    (ih : ∀ {a α zs},
      Below (.production .Statement ts ρ [.production .IfStatement us σ ys]) (.production .Statement a α zs) →
      Labels.inspect .nesting (.production .Statement a α zs) l = false →
      isLabelledFunction (.production .Statement a α zs) = false →
      All P (Flow.SwitchNested.expand Nested.eligible true (.production .Statement a α zs))) :
    All P (Flow.SwitchNested.expand Nested.eligible true
      (.production .Statement ts ρ [.production .IfStatement us σ ys])) := by
  obtain ⟨form,arms⟩ := prepared (P := fun x => All P (Flow.SwitchNested.expand Nested.eligible true x))
    site safe ih
  exact expand_of_arms form arms

end Ecma262.Runtime.ExpressionCoverage.Total.Branches
