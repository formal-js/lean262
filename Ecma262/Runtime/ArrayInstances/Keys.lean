module

public import Ecma262.Runtime.Invariants.Exotic
public import Ecma262.IndexProof

@[expose] public section

namespace Ecma262.Runtime.ArrayInstances
open Invariants

theorem not_length (idx : Ordinary.arrayIndex k = some i) : k ≠ lengthKey := by
  intro eq
  rw [eq,show Ordinary.arrayIndex lengthKey = none by decide +kernel] at idx
  contradiction

theorem index_bound (idx : Ordinary.arrayIndex k = some i) : i+1 < 2^32 := by
  have h := ((Index.fast_path (fun _ _ => false) k i).mp idx).2
  omega

def selected (n : Nat) (k : Key) : Option (Nat × Key) := do
  let i ← Ordinary.arrayIndex k
  guard (i ≥ n)
  return (i,k)

def high (a : Ordinary) (n : Nat) := a.ownPropertyKeys.reverse.filterMap (selected n)

theorem selected_iff {key : Key} : selected n key = some (i,k) ↔
    key = k ∧ Ordinary.arrayIndex k = some i ∧ n ≤ i := by
  unfold selected
  cases idx : Ordinary.arrayIndex key with
  | none =>
    change none = some (i,k) ↔ _
    constructor
    · simp
    · rintro ⟨rfl,h,_⟩; rw [idx] at h; contradiction
  | some j =>
    by_cases ge : j ≥ n
    · have pass : (guard (j ≥ n) : Option Unit) = some () := by simp [guard,ge]
      change (guard (j ≥ n) : Option Unit).bind (fun _ => some (j,key)) = _ ↔ _
      rw [pass]
      constructor
      · rintro h; cases h; exact ⟨rfl,idx,ge⟩
      · rintro ⟨rfl,h,_⟩; rw [idx] at h; cases h; rfl
    · have fail : (guard (j ≥ n) : Option Unit) = none := by unfold guard; rw [ite_eq_right ge]; rfl
      change (guard (j ≥ n) : Option Unit).bind (fun _ => some (j,key)) = _ ↔ _
      rw [fail]
      constructor
      · simp
      · rintro ⟨rfl,h,lo⟩; rw [idx] at h; cases h; contradiction

theorem high_iff (a : Ordinary) :
    (i,k) ∈ high a n ↔ (a.own k).isSome ∧ Ordinary.arrayIndex k = some i ∧ n ≤ i := by
  simp [high,List.mem_filterMap,selected_iff,ordinaryKeysDomain, and_left_comm]

theorem high_sorted (a : Ordinary) (n : Nat) :
    (high a n).Pairwise (fun x y => y.1 ≤ x.1) := by
  have rest : (Keys.other a.order ++ Keys.symbols a.order).filterMap (selected n) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro k mem
    have absent : Ordinary.arrayIndex k = none := by
      cases k with
      | sym => rfl
      | str s => simp [Keys.other,Keys.symbols] at mem; exact mem.2
    rw [selected,absent]; rfl
  let less : Nat × Key → Nat × Key → Bool := fun x y => decide (x.1 ≤ y.1)
  let sorted := (Keys.numeric a.order).mergeSort less
  have inOrder : sorted.Pairwise (fun x y => less x y = true) :=
    List.pairwise_mergeSort (by simp [less]; omega) (by simp [less]; omega) _
  have good : ∀ p ∈ sorted, Ordinary.arrayIndex p.2 = some p.1 := by
    intro p mem
    have present := (List.mergeSort_perm _ less).mem_iff.mp mem
    obtain ⟨k,_,val⟩ := List.mem_filterMap.mp present
    obtain ⟨i,idx,rfl⟩ := Option.map_eq_some_iff.mp val
    exact idx
  unfold high
  change ((sorted.map Prod.snd ++ Keys.other a.order ++ Keys.symbols a.order).reverse.filterMap _).Pairwise _
  rw [List.filterMap_reverse,List.pairwise_reverse,List.append_assoc,List.filterMap_append,
    rest,List.append_nil,List.filterMap_map,List.pairwise_filterMap]
  refine inOrder.imp_of_mem ?_
  rintro x y hx hy h ⟨i,k⟩ xok ⟨j,l⟩ yok
  obtain ⟨rfl,xi,_⟩ := selected_iff.mp xok
  obtain ⟨rfl,yj,_⟩ := selected_iff.mp yok
  rw [good x hx] at xi
  rw [good y hy] at yj
  rw [← Option.some.inj xi,← Option.some.inj yj]
  exact of_decide_eq_true h

end Ecma262.Runtime.ArrayInstances
