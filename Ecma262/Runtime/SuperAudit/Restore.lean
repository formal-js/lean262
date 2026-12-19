module

public import Ecma262.Runtime.SuperAudit.Syntax

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SuperAudit
open Grammar ASI

variable {c : Config} {nt : NT} {xs ys : List Node} {x y : Node}

/-- Supplemental replacements occur at productions other than SuperCall
and SuperProperty. Ordinary child refinement cannot change a terminal. -/
private theorem preserves (step : RefinesChildren c xs ys) (h : Begins xs) : Begins ys := by
  obtain ⟨t,tail,rfl,word⟩ := h
  cases step with
  | cons first _ => cases first; exact ⟨_,_,rfl,word⟩

private def Forest (xs : List Node) := ∀ n ∈ xs, Proper n

private theorem prod : Proper (.production nt ts env xs) ↔ (Kind nt → Begins xs) ∧ Forest xs := by
  constructor
  · intro h
    cases h with | production f children => exact ⟨f,children⟩
  · exact fun ⟨f,children⟩ => .production f children

private theorem not_kind (use : Supplemental.assignmentContext nt before lhs after = true) :
    ¬Kind nt := by
  rintro (rfl|rfl) <;> simp [Supplemental.assignmentContext] at use

theorem Proper.refined (step : Refines c x y) : Proper x → Proper y := by
  induction step using Refines.rec (motive_2 := fun xs ys _ => Forest xs → Forest ys) with
  | unchanged => exact id
  | production below ih =>
    intro ok
    obtain ⟨word,kids⟩ := prod.mp ok
    exact .production (fun h => preserves below (word h)) (ih kids)
  | grouping _ _ p _ ih | callMember _ _ p _ ih | arrow _ _ p _ ih
  | awaitExpression _ _ p _ ih =>
    intro _
    exact .production (by simp [Kind]) (List.forall_mem_singleton.mpr (ih (.parsed p)))
  | asyncArrow _ _ _ p _ _ ih body =>
    simp only [prod,Forest,List.forall_mem_cons]
    exact fun ok => ⟨by simp [Kind],ih (.parsed p),ok.2.2.1,body ok.2.2.2.1,ok.2.2.2.2⟩
  | awaitUsing _ _ p _ ih =>
    simp only [prod,Forest,List.forall_mem_cons]
    exact fun ok => ⟨by simp [Kind],.parsed p,ih ok.2.2.1,ok.2.2.2⟩
  | assignment _ _ use p _ _ ih tail =>
    simp only [prod,Forest,List.forall_mem_append,List.forall_mem_cons]
    exact fun ok => ⟨fun h => absurd h (not_kind use),ok.2.1,ih (.parsed p),tail ok.2.2.2⟩
  | nil => simp [Forest]
  | cons _ _ ih tail ok =>
    simp only [Forest,List.forall_mem_cons] at ok ⊢
    exact ⟨ih ok.1,tail ok.2⟩

private def restore : List Bool → List Node → List Node
  | _,[] => []
  | mask,n :: ns => restoreSpans mask n :: restore (mask.drop n.span.length) ns

private theorem fold_restore (xs : List Node) (mask : List Bool) (rev : List Node) :
    ((xs.zip (xs.map fun x => fun m => restoreSpans m x)).foldl
      (fun (rest,acc) (child,f) => (rest.drop child.span.length,f rest :: acc))
      (mask,rev)).2.reverse = rev.reverse ++ restore mask xs := by
  induction xs generalizing mask rev with
  | nil => simp [restore]
  | cons x xs ih => simp [restore,ih]

private theorem restore_production (nt : NT) (ts : Stream) (ρ : Env)
    (xs : List Node) (mask : List Bool) :
    restoreSpans mask (.production nt ts ρ xs) =
      .production nt (written mask ts) ρ (restore mask xs) := by
  unfold restoreSpans
  rw [Node.fold,Supplemental.fold_children]
  exact congrArg (Node.production nt (written mask ts) ρ) (fold_restore xs mask [])

private theorem restore_forest (mask : List Bool)
    (ok : ∀ x ∈ xs, ∀ m, Proper (restoreSpans m x)) :
    ∀ y ∈ restore mask xs, Proper y := by
  induction xs generalizing mask with
  | nil => simp [restore]
  | cons x xs ih =>
    exact List.forall_mem_cons.mpr ⟨ok _ (.head _) _,ih _ (fun y mem => ok y (.tail _ mem))⟩

theorem Proper.restored (ok : Proper x) (mask : List Bool) : Proper (restoreSpans mask x) := by
  induction ok generalizing mask with
  | terminal => exact .terminal
  | token lexical => exact .token lexical
  | production first _ ih =>
    rw [restore_production]
    refine .production ?_ (restore_forest mask ih)
    intro kind
    obtain ⟨t,tail,rfl,word⟩ := first kind
    exact ⟨_,_,rfl,word⟩

theorem Proper.text (parsed : ASI.RefinedText c goal args src x) : Proper x := by
  cases parsed with
  | parsed _ p _ complete => exact (refined complete.refines (.parsed p)).restored _

end Ecma262.Runtime.SuperAudit
