module

public import Ecma262.Runtime.SourceDecision.Blocks.Static

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceDecision.Blocks
open Grammar Grammar.ASI SourceAgreement SourceAgreement.Blocks

/-- Terminals retain punctuation from the augmented stream. This includes
virtual semicolons even though parent spans have been restored. -/
inductive Marks : Node → Prop where
  | terminal (ok : punctuation ts) : Marks (.terminal ts)
  | token : Marks (.token nt t xs)
  | production (below : ∀ x ∈ xs, Marks x) : Marks (.production nt ts e xs)

namespace Marks
variable {n : Node}

theorem raw (span : Spanned n) (ok : punctuation n.span) : Marks n := by
  induction span with
  | terminal => exact .terminal ok
  | token => exact .token
  | production eq _ ih =>
    apply Marks.production
    intro x mem
    apply ih x mem
    intro t h
    exact ok t (by rw [Node.span,← eq]; exact List.mem_flatMap.mpr ⟨_,mem,h⟩)

private theorem children (xs : List Node) (mask : List Bool) (acc : List Node)
    (prior : ∀ x ∈ acc, Marks x)
    (ih : ∀ x ∈ xs, ∀ m, Marks (restoreSpans m x)) :
    ∀ x ∈ ((xs.zip (xs.map fun x => fun m => restoreSpans m x)).foldl
      (fun (rest,out) (child,f) => (rest.drop child.span.length,f rest :: out))
      (mask,acc)).2, Marks x := by
  induction xs generalizing mask acc with
  | nil => exact prior
  | cons x xs tail =>
    simp only [List.map_cons,List.zip_cons_cons,List.foldl_cons]
    apply tail _ _ _ (fun _ h => ih _ (.tail _ h))
    exact List.forall_mem_cons.mpr ⟨ih _ (.head _) _,prior⟩

theorem restored (ok : Marks n) (mask : List Bool) : Marks (restoreSpans mask n) := by
  induction ok generalizing mask with
  | terminal ok => exact .terminal ok
  | token => exact .token
  | @production xs nt ts e _ ih =>
    unfold restoreSpans
    rw [Node.fold,Supplemental.fold_children]
    apply Marks.production
    intro x h
    exact children xs mask [] (by simp) ih x (List.mem_reverse.mp h)

theorem from_text (parse : Text c goal [] src n) (ok : punctuation n.span) : Marks n := by
  cases parse with
  | parsed _ p steps ref =>
    rw [restored_root p steps ref] at ok
    have h := (spanned_root p).refines ref
    exact (raw h (by rw [←ref.span,root_span]; exact augmented steps ok)).restored _

theorem child (ok : Marks n) (mem : x ∈ n.children)
    (prod : n = .production nt ts e xs) : Marks x := by
  subst n
  cases ok with | production below => exact below _ mem

theorem direct (ok : Marks n) : Contains.instanceOf n (.terminal "super") = false := by
  cases ok with
  | token | production => rfl
  | @terminal ts marks =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      have start := marks t (.head _)
      change (spelling (t :: ts) == [115,117,112,101,114]) = false
      rcases start with h|h|h <;> simp [spelling,h] <;> intro bad <;> exact False.elim (by revert bad; decide)

theorem absent (plain : Plain n) (ok : Marks n) :
    containsSymbol n (.terminal "super") = false := by
  induction plain with
  | terminal => rfl
  | @production nt ts e xs tag scope all ih =>
    let sym := GrammarSymbol.terminal "super"
    let below := xs.zip (xs.map (Node.fold (Contains.foldStep sym)))
    have clear : (below.any fun (x,r) => Contains.instanceOf x sym || r.found) = false := by
      cases ok with
      | production sub =>
        unfold below
        clear tag scope all
        induction xs with
        | nil => rfl
        | cons x xs tail =>
          have later := tail (fun _ h => ih _ (.tail _ h)) (fun _ h => sub _ (.tail _ h))
          simp only [List.map_cons,List.zip_cons_cons,List.any_cons]
          rw [(sub x (.head _)).direct]
          exact Bool.or_eq_false_iff.mpr ⟨ih _ (.head _) (sub x (.head _)),later⟩
    unfold containsSymbol
    rw [Node.fold,Supplemental.fold_children]
    change Contains.search sym nt below = false
    simp only [relevant,List.mem_cons,List.not_mem_nil,or_false] at tag
    repeat' first | exact clear | (rcases tag with rfl | tag) | subst_vars

end Marks
end Ecma262.Runtime.SourceDecision.Blocks
