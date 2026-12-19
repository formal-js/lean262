module

public import Ecma262.CollectionCost.Access
public import Ecma262.Collections

@[expose] public section

namespace Ecma262.CollectionCost
open Collections ValueDomain

variable {α : Type}

/-- Count visits to the slots in the specification list, including
tombstones. The second projection records the exact lookup result. -/
def probe (key : Value) : Entries α → Nat × Option α
  | [] => (0,none)
  | some (k,v)::xs =>
    if k = canon key then (1,some v) else
    let rest := probe key xs
    (rest.1 + 1,rest.2)
  | none::xs =>
    let rest := probe key xs
    (rest.1 + 1,rest.2)

theorem answer (key : Value) (xs : Entries α) : (probe key xs).2 = lookup key xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with _|⟨k,v⟩
    · exact ih
    simp only [probe,lookup]
    split <;> first | rfl | exact ih

theorem absent (key : Value) (xs : Entries α) (miss : lookup key xs = none) :
    (probe key xs).1 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with _|⟨k,v⟩
    · exact congrArg Nat.succ (ih miss)
    simp only [probe, List.length_cons]
    simp only [lookup] at miss
    split at miss
    · contradiction
    rename_i no
    rw [ite_eq_right no, ih miss]

/-- Query all live keys once each. The list and the accesses can use
objects as keys for any of the four kinds. -/
def dense (v : α) : Nat → Entries α
  | 0 => []
  | n+1 => some (.object ⟨n⟩,v) :: dense v n

theorem live (v : α) (n : Nat) : size (dense v n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [size,dense] at *; exact ih

theorem fresh (v : α) {i n : Nat} (h : n ≤ i) :
    lookup (.object ⟨i⟩) (dense v n) = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have diff : n ≠ i := by omega
    simp [dense,lookup,canon,Value.canonicalizeKeyedCollectionKey,diff,ih (by omega)]

theorem hit (v : α) {i n : Nat} (h : i < n) :
    probe (.object ⟨i⟩) (dense v n) = (n-i,some v) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases eq : i = n
    · subst i; simp [dense,probe,canon,Value.canonicalizeKeyedCollectionKey]
    · have diff : n ≠ i := Ne.symm eq
      simp [dense,probe,canon,Value.canonicalizeKeyedCollectionKey,diff,ih (by omega)]
      omega

def costs (v : α) (n : Nat) :=
  (List.range n).map fun i => (probe (.object ⟨i⟩) (dense v n)).1

theorem sample_count (v : α) (n : Nat) : (costs v n).length = n := by simp [costs]

theorem samples (v : α) (n : Nat) :
    costs v n = (List.range n).map (fun i => n - i) := by
  apply List.map_congr_left
  intro i hi
  rw [hit v (List.mem_range.mp hi)]

theorem costs_step (v : α) (n : Nat) : costs v (n+1) = (n+1) :: costs v n := by
  rw [samples,samples,List.range_succ_eq_map]
  simp [Function.comp_def]

theorem triangular (v : α) (n : Nat) : 2 * (costs v n).sum = (n+1)*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [costs_step,List.sum_cons,Nat.mul_add,ih,Nat.mul_succ (n+1+1) n,Nat.succ_mul (n+1) n]
    omega

end Ecma262.CollectionCost
