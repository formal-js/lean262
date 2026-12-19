module

public import Ecma262.Runtime.StableSort.Plan

@[expose] public section

namespace Ecma262.Runtime.StableSort
open Ecma262.Runtime.Sort

theorem insert_sorted {items : List Value} {f : Table} (laws : Laws items f)
    (i : Fin items.length) (xs : List (Fin items.length))
    (prior : ∀ j ∈ xs, i < j) (sorted : xs.Pairwise (Earlier (table items f))) :
    ((insert i xs).eval (table items f)).val.Pairwise (Earlier (table items f)) := by
  induction xs with
  | nil => exact List.pairwise_singleton _ _
  | cons j xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    obtain ⟨ij,others⟩ := List.forall_mem_cons.mp prior
    rw [insert,Plan.eval]
    split
    · rename_i ji
      rw [Plan.eval_bind]
      refine List.pairwise_cons.mpr ⟨?_,ih others rest⟩
      intro k mem
      let result := (insert i xs).eval (table items f)
      have inside := result.property.mem_iff.mp mem
      rcases List.mem_cons.mp inside with eq|tail
      · subst k; exact .inl ji
      · exact first k tail
    · rename_i ji
      have front := keep_front laws ij ji
      refine List.pairwise_cons.mpr ⟨?_,sorted⟩
      intro k mem
      rcases List.mem_cons.mp mem with eq|tail
      · subst k; exact front
      · exact trans laws front (first k tail)

theorem sort_sorted {items : List Value} {f : Table} (laws : Laws items f)
    (xs : List (Fin items.length)) (ascending : xs.Pairwise (· < ·)) :
    ((sort xs).eval (table items f)).val.Pairwise (Earlier (table items f)) := by
  induction xs with
  | nil => exact .nil
  | cons i xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ascending
    rw [sort,Plan.eval_bind,Plan.eval_bind]
    let tail := (sort xs).eval (table items f)
    exact insert_sorted laws i tail.val (fun j mem => first j (tail.property.mem_iff.mp mem)) (ih rest)

theorem ascending (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj ordered
  rw [List.getElem_finRange,List.getElem_finRange]
  exact ordered

abbrev All (n : Nat) := Rearrangement (List.finRange n)

namespace All

theorem count (xs : All n) : xs.val.length = n :=
  xs.property.length_eq.trans List.length_finRange

theorem appears (xs : All n) (i : Fin n) : xs.val.idxOf i < xs.val.length :=
  List.idxOf_lt_length_of_mem (xs.property.mem_iff.mpr (List.mem_finRange i))

def position (xs : All n) (i : Fin n) : Fin n :=
  ⟨xs.val.idxOf i,Nat.lt_of_lt_of_eq (appears xs i) (count xs)⟩

def original (xs : All n) (p : Fin n) : Fin n :=
  xs.val[p.val]'(by rw [count xs]; exact p.isLt)

/-- Use the index of each original occurrence, never the first equal
value in the output. Repeated values remain distinct occurrences. -/
def permutation (xs : All n) : Permutation n where
  position := position xs
  original := original xs
  left i := List.getElem_idxOf (appears xs i)
  right p := Fin.ext ((xs.property.symm.nodup (List.nodup_finRange n)).idxOf_getElem
    p.val (by rw [count xs]; exact p.isLt))

theorem placed {items : List Value} {f : Table} (laws : Laws items f)
    (xs : All items.length) (ordered : xs.val.Pairwise (Earlier (table items f)))
    (i j : Fin items.length) (before : Earlier (table items f) i j) :
    (permutation xs).position i < (permutation xs).position j := by
  change xs.val.idxOf i < xs.val.idxOf j
  by_cases after : xs.val.idxOf j < xs.val.idxOf i
  · have wrong := List.pairwise_iff_getElem.mp ordered _ _ (appears xs j) (appears xs i) after
    rw [List.getElem_idxOf,List.getElem_idxOf] at wrong
    exact False.elim (irreflexive laws i (trans laws before wrong))
  · by_cases eq : xs.val.idxOf j = xs.val.idxOf i
    · have ji : j = i := by
        have e := congrArg (fun k => xs.val[k]?) eq
        simp only [List.getElem?_eq_getElem (appears xs j),List.getElem?_eq_getElem (appears xs i),
          List.getElem_idxOf,Option.some.injEq] at e
        exact e
      subst j
      exact False.elim (irreflexive laws i before)
    · omega

theorem stable {items : List Value} {f : Table} (laws : Laws items f)
    (xs : All items.length) (ordered : xs.val.Pairwise (Earlier (table items f))) :
    Stable items f (permutation xs) :=
  ⟨fun i j lt => placed laws xs ordered i j (.inl lt),
   fun i j ij eq => placed laws xs ordered i j (.inr ⟨eq,ij⟩)⟩

end All

def algorithm (n : Nat) : Plan n (Permutation n) :=
  (sort (List.finRange n)).bind fun xs => .done (All.permutation xs)

theorem algorithm_bounded (n : Nat) :
    (algorithm n).Bounded (comparisons n) := by
  have bound := sort_bounded (List.finRange n)
  rw [List.length_finRange] at bound
  exact Plan.Bounded.bind (b := 0) bound (fun _ => trivial)

theorem algorithm_stable {items : List Value} {f : Table} (laws : Laws items f) :
    Stable items f ((algorithm items.length).eval (table items f)) := by
  rw [algorithm,Plan.eval_bind]
  exact All.stable laws _ (sort_sorted laws _ (ascending items.length))

end Ecma262.Runtime.StableSort
