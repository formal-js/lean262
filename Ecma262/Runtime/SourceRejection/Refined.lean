module

public import Ecma262.Runtime.SourceRejection.Literals
public import Ecma262.Runtime.Conformance
public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceRejection
open Grammar Conformance

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def Extractable (literal : Node) : Prop :=
  ∃ b f, RegExp.literalText literal = some (b,f)

def Well (n : Node) : Prop := ∀ literal ∈ regularExpressions n, Extractable literal
def Forest (xs : List Node) : Prop := ∀ n ∈ xs, Well n

private theorem cons_iff : Forest (x :: xs) ↔ Well x ∧ Forest xs := by
  simp [Forest]

private theorem nil_iff : Forest [] ↔ True := by simp [Forest]

private theorem append_iff : Forest (xs ++ ys) ↔ Forest xs ∧ Forest ys := by
  simp [Forest,or_imp,forall_and]

private theorem flatten_iff {xs : List Node} :
    (∀ l ∈ (xs.map regularExpressions).flatten, Extractable l) ↔ Forest xs := by
  simp only [List.mem_flatten,List.mem_map,Forest,Well]
  constructor
  · exact fun h n mem l inN => h l ⟨_,⟨n,mem,rfl⟩,inN⟩
  · rintro h l ⟨_,⟨n,mem,rfl⟩,inN⟩
    exact h n mem l inN

private theorem prod_iff : Well (.production nt ts env xs) ↔ Forest xs := by
  unfold Well regularExpressions
  rw [Node.fold,Supplemental.fold_children]
  exact flatten_iff

private theorem terminal : Well (.terminal ts) := by
  intro l mem
  cases mem

private theorem token (t : Token)
    (sub : Derivation c (productions c) env [.call nt args] (input t.text) [])
    (well : Forest sub.forest) : Well (.token nt t sub.forest) := by
  unfold Well regularExpressions
  rw [Node.fold,Supplemental.fold_children]
  split
  · intro l mem
    rw [List.mem_singleton.mp mem]
    rename_i eq
    cases (Node.token.inj eq).1
    exact matched t sub rfl
  · exact flatten_iff.mpr well

theorem derived (d : Derivation c (productions c) env atoms ts rest) : Forest d.forest := by
  induction d with
  | done => exact nil_iff.mpr trivial
  | chars _ _ ih | word _ _ ih | char _ _ ih => exact cons_iff.mpr ⟨terminal,ih⟩
  | noLT _ _ ih | look _ _ ih | skip _ ih | take _ ih => exact ih
  | call _ _ _ _ _ sub ih => exact cons_iff.mpr ⟨prod_iff.mpr sub,ih⟩
  | token sub _ inner ih => exact cons_iff.mpr ⟨token _ sub inner,ih⟩

theorem parsed (p : Parse c goal args tokens) : Well (root p) := by
  cases p with
  | call _ _ sub _ next =>
    cases next
    exact prod_iff.mpr (derived sub)

/-- Re-parsing a cover can change the tree. Every replacement carries
its own complete derivation of the replacement goal. -/
theorem refined (step : Refines c x y) : Well x → Well y := by
  induction step using Refines.rec (motive_2 := fun xs ys _ => Forest xs → Forest ys) with
  | unchanged => exact id
  | production _ ih => exact fun well => prod_iff.mpr (ih (prod_iff.mp well))
  | grouping _ _ p _ ih | callMember _ _ p _ ih | arrow _ _ p _ ih
  | awaitExpression _ _ p _ ih =>
    simp only [prod_iff,cons_iff,nil_iff,and_true]
    exact fun _ => ih (parsed p)
  | asyncArrow _ _ _ p _ _ ih body =>
    simp only [prod_iff,cons_iff,nil_iff,and_true]
    exact fun well => ⟨ih (parsed p),well.2.1,body well.2.2⟩
  | awaitUsing _ _ p _ ih =>
    simp only [prod_iff,cons_iff,nil_iff,and_true]
    exact fun well => ⟨parsed p,ih well.2.1,well.2.2⟩
  | assignment _ _ _ p _ _ ih tail =>
    simp only [prod_iff,append_iff,cons_iff]
    exact fun well => ⟨well.1,ih (parsed p),tail well.2.2⟩
  | nil => exact nil_iff.mpr trivial
  | cons _ _ ih tail well =>
    simp only [cons_iff] at well ⊢
    exact ⟨ih well.1,tail well.2⟩

private theorem restoreChildren (xs : List Node) (mask : List Bool) (rev : List Node)
    (ok : Forest rev) (ih : ∀ x ∈ xs, ∀ m, Well (ASI.restoreSpans m x)) :
    Forest (((xs.zip (xs.map fun x => fun m => ASI.restoreSpans m x)).foldl
      (fun (rest,acc) (child,f) => (rest.drop child.span.length, f rest :: acc))
      (mask,rev)).2.reverse) := by
  induction xs generalizing mask rev with
  | nil => simpa [Forest] using ok
  | cons x xs tail =>
    apply tail _ _ (cons_iff.mpr ⟨ih x (.head _) mask,ok⟩)
    exact fun y mem => ih y (.tail _ mem)

theorem restored (n : Node) : Well n → ∀ mask, Well (ASI.restoreSpans mask n) := by
  induction n using Supplemental.childrenInduction with
  | step n ih =>
    intro well mask
    cases n with
    | terminal | token => exact well
    | production nt ts env xs =>
      unfold ASI.restoreSpans
      rw [Node.fold,Supplemental.fold_children]
      apply prod_iff.mpr
      exact restoreChildren xs mask [] (nil_iff.mpr trivial)
        (fun x mem => ih x mem (prod_iff.mp well x mem))

theorem extractable (parse : ASI.RefinedText c goal args src n) : Well n := by
  cases parse with
  | parsed _ p _ complete => exact restored _ (refined complete.refines (parsed p)) _

end Ecma262.Runtime.SourceRejection
