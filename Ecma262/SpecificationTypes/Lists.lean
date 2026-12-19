module

public import Ecma262.Runtime.ModuleNamespace
public import Ecma262.Comparison

@[expose] public section

namespace Ecma262.SpecificationTypes

/-- Indexing a list-concatenation counts from zero and skips every
element of each preceding list, including empty lists. -/
theorem concatenation (before after : List (List α)) (xs : List α) (i : Nat)
    (bound : i < xs.length) :
    (before ++ xs :: after).flatten[before.flatten.length + i]? = some xs[i] := by
  simp only [List.flatten_append,List.flatten_cons]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left bound,List.getElem?_eq_getElem bound]

/-- At the first difference one list has ended or the numeric value of
its code unit is smaller. No pairing of surrogate code units occurs. -/
def Earlier (a b : Units) : Prop :=
  ∃ i : Nat, (∀ j : Nat, j < i → a[j]? = b[j]?) ∧
    ((a[i]? = none ∧ b[i]? ≠ none) ∨
      ∃ u v : Unit16, a[i]? = some u ∧ b[i]? = some v ∧ u.val < v.val)

theorem earlier_iff (a b : Units) : Earlier a b ↔ a < b := by
  constructor
  · rintro ⟨i,same,next⟩
    induction i generalizing a b with
    | zero =>
      cases a <;> cases b <;> simp at next
      · exact List.Lex.nil
      · exact List.Lex.rel next
    | succ i ih =>
      have h := same 0 (Nat.zero_lt_succ _)
      cases a <;> cases b <;> simp at h
      · simp at next
      subst_vars
      apply List.Lex.cons
      exact ih _ _ (fun j hj => same (j+1) (Nat.succ_lt_succ hj)) next
  · intro lt
    change List.Lex (· < ·) a b at lt
    induction lt with
    | nil => exact ⟨0,by simp,.inl ⟨rfl,by simp⟩⟩
    | rel h => exact ⟨0,by simp,.inr ⟨_,_,rfl,rfl,h⟩⟩
    | cons h ih =>
      obtain ⟨i,same,next⟩ := ih
      refine ⟨i+1,?_,next⟩
      intro j lt
      cases j with
      | zero => rfl
      | succ j => exact same j (Nat.lt_of_succ_lt_succ lt)

/-- Both evaluation orders in IsLessThan implement the same character
comparison when the operands are Strings. -/
theorem less_than (cfg : RealmOptions) (a b : JSString) (leftFirst : Bool) :
    isLessThan cfg (.string a) (.string b) leftFirst = .done (some true) ↔ Earlier a.val b.val := by
  rw [earlier_iff]
  cases leftFirst <;>
    change Eval.done (some (decide (a.val < b.val))) = Eval.done (some true) ↔ _ <;> simp

def Sorted (xs : List JSString) : Prop :=
  xs.Pairwise fun a b => Earlier a.val b.val ∨ a = b

theorem sorted_iff (xs : List JSString) :
    Sorted xs ↔ xs.Pairwise fun a b => a.val ≤ b.val := by
  simp only [Sorted,earlier_iff,List.le_iff_lt_or_eq,Subtype.ext_iff]

/-- A permutation and pairwise code-unit ordering completely determine
the sequence, even if the input list contains repetitions. -/
theorem module_order (xs ys : List JSString) :
    Runtime.sortModuleExports xs = ys ↔ ys.Perm xs ∧ Sorted ys := by
  have ordered := List.pairwise_mergeSort
    (le := fun a b : JSString => decide (a.val ≤ b.val))
    (fun _ _ _ ab bc => decide_eq_true (List.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc)))
    (by intro a b; simp only [Bool.or_eq_true,decide_eq_true_eq]; exact List.le_total _ _) xs
  simp only [decide_eq_true_eq] at ordered
  have perm : (Runtime.sortModuleExports xs).Perm xs := List.mergeSort_perm _ _
  rw [sorted_iff]
  constructor
  · rintro rfl
    exact ⟨perm,ordered⟩
  · rintro ⟨reordered,sorted⟩
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ ab ba => Subtype.ext (List.le_antisymm ab ba))
      ordered sorted (perm.trans reordered.symm)

end Ecma262.SpecificationTypes
