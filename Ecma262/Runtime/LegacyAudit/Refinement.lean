module

public import Ecma262.Runtime.LegacyAudit.Grammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LegacyAudit
open Grammar ASI

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem tags (step : RefinesChildren c xs ys) :
    xs.map Node.symbol = ys.map Node.symbol := by
  induction step using RefinesChildren.rec (motive_1 := fun _ _ _ => True) with
  | nil => rfl
  | cons h _ _ ih => simp only [List.map_cons,h.symbol,ih]
  | _ => trivial

private theorem target (whereUsed : Supplemental.assignmentContext nt before cover after = true)
    (old : cover.symbol = some .LeftHandSideExpression)
    (new : replacement.symbol = some .AssignmentPattern)
    (sub : RefinesChildren c after out)
    (ok : fits nt ((before ++ cover :: after).map Node.symbol) = true) :
    fits nt ((before ++ replacement :: out).map Node.symbol) = true := by
  unfold Supplemental.assignmentContext at whereUsed
  split at whereUsed
  · rfl
  · simp only [List.map_append,List.map_cons,old,new,tags sub,fits,List.all_append,List.all_cons,
      List.contains_append,List.contains_cons] at ok ⊢
    exact ok
  · rfl
  · simp at whereUsed

private theorem rootTag (d : Parse c n args ts) : (root d).symbol = some n := by
  cases d with
  | call _ _ _ _ next => cases next; rfl

theorem Form.refines (ok : Form tree) (step : Refines c tree out) : Form out := by
  induction step using Refines.rec (motive_2 := fun xs ys _ =>
      (∀ x ∈ xs, Form x) → ∀ y ∈ ys, Form y) with
  | unchanged => exact ok
  | production below ih =>
    cases ok with
    | prod shape each => exact .prod ((tags below) ▸ shape) (ih each)
  | grouping _ _ p sub ih | callMember _ _ p sub ih
  | awaitExpression _ _ p sub ih | arrow _ _ p sub ih =>
    refine .prod rfl ?_
    intro x m; cases List.mem_singleton.mp m; exact ih (parsed p)
  | asyncArrow _ _ _ p sub body lead tail =>
    cases ok with
    | prod _ each =>
      refine .prod rfl ?_
      intro x m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · exact lead (parsed p)
      · exact each _ (.tail _ (.head _))
      · exact tail (each _ (.tail _ (.tail _ (.head _))))
  | awaitUsing _ _ p rest ih =>
    cases ok with
    | prod _ each =>
      refine .prod rfl ?_
      intro x m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · exact parsed p
      · exact ih (each _ (.tail _ (.head _)))
      · exact each _ (.tail _ (.tail _ (.head _)))
  | assignment _ old whereUsed p sub rest lead tail =>
    cases ok with
    | prod shape each =>
      refine .prod (target whereUsed old (by rw [←sub.symbol]; exact rootTag p) rest shape) ?_
      intro x m
      rcases List.mem_append.mp m with left|right
      · exact each _ (List.mem_append_left _ left)
      rcases List.mem_cons.mp right with rfl|m
      · exact lead (parsed p)
      · exact tail (fun _ h => each _ (List.mem_append_right _ (.tail _ h))) x m
  | nil => rename_i h; cases h
  | cons _ _ a b =>
    rename_i each x m
    rcases List.mem_cons.mp m with rfl|m
    · exact a (each _ (.head _))
    · exact b (fun _ h => each _ (.tail _ h)) x m

def restored : List Bool → List Node → List Node
  | _, [] => []
  | mask, x :: xs => restoreSpans mask x :: restored (mask.drop x.span.length) xs

private theorem fold (xs : List Node) (mask : List Bool) (rev : List Node) :
    ((xs.zip (xs.map fun x => fun m => restoreSpans m x)).foldl
      (fun (rest,acc) (child,f) => (rest.drop child.span.length,f rest :: acc))
      (mask,rev)).2.reverse = rev.reverse ++ restored mask xs := by
  induction xs generalizing mask rev with
  | nil => simp [restored]
  | cons x xs ih => simp [restored,ih]

theorem production (nt : NT) (ts : Stream) (env : Env)
    (xs : List Node) (mask : List Bool) :
    restoreSpans mask (.production nt ts env xs) =
      .production nt (written mask ts) env (restored mask xs) := by
  unfold restoreSpans
  rw [Node.fold,Supplemental.fold_children]
  exact congrArg (Node.production nt (written mask ts) env) (fold xs mask [])

private theorem same (xs : List Node) (mask : List Bool) :
    (restored mask xs).map Node.symbol = xs.map Node.symbol := by
  induction xs generalizing mask with
  | nil => rfl
  | cons x xs ih =>
    simp only [restored,List.map_cons,ih]
    cases x <;> rfl

theorem Form.restore (ok : Form tree) (mask : List Bool) : Form (restoreSpans mask tree) := by
  induction ok generalizing mask with
  | terminal => exact .terminal
  | token => exact .token
  | @prod nt xs ts ρ shape each ih =>
    rw [production]
    refine .prod (by rw [same]; exact shape) ?_
    clear each shape
    induction xs generalizing mask with
    | nil => intro _ h; cases h
    | cons x xs tail =>
      intro y m
      rcases List.mem_cons.mp m with rfl|m
      · exact ih _ (.head _) _
      exact tail (fun z h => ih _ (.tail _ h)) _ _ m

theorem source (d : RefinedText c nt args src tree) : Form tree := by
  cases d with
  | parsed _ parse _ full => exact ((parsed parse).refines full.refines).restore _

end Ecma262.Runtime.LegacyAudit
