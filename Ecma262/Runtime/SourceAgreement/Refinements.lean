module

public import Ecma262.Runtime.SourceAgreement.Alignment

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement
open Grammar Grammar.ASI

/-- The same literal test applies to every supplemental parse, since each
replacement derives precisely its old span under a syntactic goal. -/
theorem Aligned.refines (ok : Aligned tree) (step : Refines c tree out) : Aligned out := by
  induction step using Refines.rec (motive_2 := fun xs ys _ =>
      (∀ x ∈ xs, Aligned x) → ∀ y ∈ ys, Aligned y) with
  | unchanged => exact ok
  | production below ih =>
    cases ok with
    | production span each =>
      refine .production ?_ (ih each)
      rw [List.flatMap_def,←below.spans,←List.flatMap_def,span]
  | grouping _ _ p sub ih | callMember _ _ p sub ih
  | awaitExpression _ _ p sub ih | arrow _ _ p sub ih =>
    cases ok with
    | production span _ =>
      refine .production ?_ ?_
      · simpa only [List.flatMap_cons,List.flatMap_nil,←sub.span,root_span] using span
      · intro x m; cases List.mem_singleton.mp m; exact ih (aligned_root rfl p)
  | asyncArrow _ _ _ p sub body lead tail =>
    cases ok with
    | production span each =>
      refine .production ?_ ?_
      · simpa only [List.flatMap_cons,List.flatMap_nil,←sub.span,root_span,body.span] using span
      · intro x m
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl|rfl
        · exact lead (aligned_root rfl p)
        · exact each _ (.tail _ (.head _))
        · exact tail (each _ (.tail _ (.tail _ (.head _))))
  | awaitUsing _ _ p rest ih =>
    cases ok with
    | production span each =>
      refine .production ?_ ?_
      · simpa only [List.flatMap_cons,List.flatMap_nil,root_span,rest.span] using span
      · intro x m
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl|rfl
        · exact aligned_root rfl p
        · exact ih (each _ (.tail _ (.head _)))
        · exact each _ (.tail _ (.tail _ (.head _)))
  | assignment _ _ _ p sub rest lead tail =>
    cases ok with
    | production span each =>
      refine .production ?_ ?_
      · simpa only [List.flatMap_def,List.map_append,List.map_cons,←sub.span,root_span,rest.spans] using span
      · intro x m
        rcases List.mem_append.mp m with left|right
        · exact each _ (List.mem_append_left _ left)
        rcases List.mem_cons.mp right with rfl|m
        · exact lead (aligned_root rfl p)
        · exact tail (fun _ h => each _ (List.mem_append_right _ (.tail _ h))) x m
  | nil => rename_i h; cases h
  | cons _ _ a b =>
    rename_i each x m
    rcases List.mem_cons.mp m with rfl|m
    · exact a (each _ (.head _))
    · exact b (fun _ h => each _ (.tail _ h)) x m

private def restored : List Bool → List Node → List Node
  | _, [] => []
  | mask, x :: xs => restoreSpans mask x :: restored (mask.drop x.span.length) xs

private theorem fold (xs : List Node) (mask : List Bool) (rev : List Node) :
    ((xs.zip (xs.map fun x => fun m => restoreSpans m x)).foldl
      (fun (rest,acc) (child,f) => (rest.drop child.span.length,f rest :: acc))
      (mask,rev)).2.reverse = rev.reverse ++ restored mask xs := by
  induction xs generalizing mask rev with
  | nil => simp [restored]
  | cons x xs ih => simp [restored,ih]

private theorem production (nt : NT) (ts : Stream) (env : Env)
    (xs : List Node) (mask : List Bool) :
    restoreSpans mask (.production nt ts env xs) =
      .production nt (written mask ts) env (restored mask xs) := by
  unfold restoreSpans
  rw [Node.fold,Supplemental.fold_children]
  exact congrArg (Node.production nt (written mask ts) env) (fold xs mask [])

/-- Restoration deletes virtual semicolons only in syntactic production
spans. In particular the literal token and both lexical child spans survive. -/
theorem restored_reading (mask : List Bool) (tree : Node) (value : Option (Source × Source)) :
    Reading (restoreSpans mask tree) value ↔ Reading tree value := by
  induction tree using Supplemental.childrenInduction generalizing mask with
  | step x ih =>
    cases x with
    | terminal | token => rfl
    | production nt ts env xs =>
      rw [production,production_observed,production_observed]
      change ∀ y ∈ xs, ∀ m, Reading (restoreSpans m y) value ↔ Reading y value at ih
      induction xs generalizing mask with
      | nil => simp [restored]
      | cons x xs tail =>
        simp only [restored,List.mem_cons,or_and_right,exists_or,exists_eq_left,ih x (.head _) mask,tail (mask.drop x.span.length)
          (fun _ h => ih _ (.tail _ h))]

theorem restored_observed (mask : List Bool) (tree : Node) (b f : Source) :
    Observed (restoreSpans mask tree) b f ↔ Observed tree b f :=
  restored_reading mask tree (some (b,f))

end Ecma262.Runtime.SourceAgreement
