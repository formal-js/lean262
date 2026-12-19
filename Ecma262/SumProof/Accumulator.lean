module

public import Ecma262.Math
public import Ecma262.RoundingProof

@[expose] public section

namespace Ecma262.Math.Precise
open Number
set_option exponentiation.threshold 2200

/-- The exact real sum of a finite list is total / 2^1074. Nonfinite
inputs are classified separately and never use this numerator. -/
def component : Number → Int
  | .finite s m => signed s (ticks m)
  | _ => 0

def total (xs : List Number) := (xs.map component).sum

/-- A direct specification on a list, independent of the execution order
and the accumulator. Only an empty or all-negative-zero list returns -0. -/
def Correct (xs : List Number) (z : Number) : Prop :=
  if .nan ∈ xs ∨ (.inf false ∈ xs ∧ .inf true ∈ xs) then z = .nan
  else if .inf false ∈ xs then z = .inf false
  else if .inf true ∈ xs then z = .inf true
  else if ∀ n ∈ xs, n = negZero then z = negZero
  else NumberFor (total xs) scale z

def summary (xs : List Number) : Sum :=
  if .nan ∈ xs ∨ (.inf false ∈ xs ∧ .inf true ∈ xs) then .nan
  else if .inf false ∈ xs then .inf false
  else if .inf true ∈ xs then .inf true
  else if ∀ n ∈ xs, n = negZero then .minusZero
  else .finite (total xs)

theorem minus_total (h : ∀ n ∈ xs, n = negZero) : total xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨rfl,tail⟩ := List.forall_mem_cons.mp h
    change component negZero + total xs = (0:Int)
    rw [ih tail,Int.add_zero]; rfl

theorem total_append (xs : List Number) (x : Number) :
    total (xs ++ [x]) = total xs + component x := by
  simp [total,List.sum_append]

theorem summary_append (xs : List Number) (x : Number) :
    summary (xs ++ [x]) = (summary xs).accumulate x := by
  have neg : (∀ n ∈ xs ++ [x], n = negZero) ↔ (∀ n ∈ xs, n = negZero) ∧ x = negZero := by
    simp only [List.mem_append,List.mem_singleton,or_imp,forall_and]
    simp
  unfold summary
  simp only [neg]
  simp only [List.mem_append,List.mem_singleton,total_append]
  cases x with
  | nan => simp; repeat' first | rfl | split
  | inf b =>
    cases b <;> by_cases nan : Number.nan ∈ xs <;> by_cases pos : Number.inf false ∈ xs <;>
      by_cases minus : Number.inf true ∈ xs <;>
      simp [nan,pos,minus] <;> repeat' first | rfl | split
  | finite s m =>
    simp only [reduceCtorEq,or_false]
    split
    · rfl
    split
    · rfl
    split
    · rfl
    by_cases all : ∀ n ∈ xs, n = negZero
    · rw [minus_total all, ite_eq_left all]
      simp only [and_iff_right all]
      cases s <;> simp [negZero,Sum.accumulate,component]
    · rw [ite_eq_right all,ite_eq_right (fun h => all h.1)]; rfl

theorem fold_append (xs ys : List Number) :
    ys.foldl Sum.accumulate (summary xs) = summary (xs ++ ys) := by
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons,← summary_append,ih,List.append_assoc,List.singleton_append]

theorem fold_summary (xs : List Number) :
    xs.foldl Sum.accumulate .minusZero = summary xs := fold_append [] xs

theorem finish_exact (z : Int) (n : Number) :
    NumberFor z scale n ↔ (Sum.finite z).finish = n := by
  have pos : 0 < scale := by decide
  rw [rational_iff z scale pos n,Sum.finish]
  have scaled := roundTicks_scaled (decide (z < 0)) z.natAbs 1 scale (by decide) pos
  simp only [Nat.one_mul] at scaled
  rw [scaled]

theorem correct_iff (xs : List Number) (z : Number) :
    Correct xs z ↔ (summary xs).finish = z := by
  unfold Correct summary
  repeat' first | split | exact eq_comm | exact finish_exact _ _

theorem accumulator_iff (xs : List Number) (z : Number) :
    Correct xs z ↔ (xs.foldl Sum.accumulate .minusZero).finish = z := by
  rw [fold_summary,correct_iff]

theorem permutation (perm : xs.Perm ys) (n : Number) : Correct xs n ↔ Correct ys n := by
  have totals : total xs = total ys := by
    induction perm with
    | nil => rfl
    | cons x _ ih => exact congrArg (component x + ·) ih
    | swap => simp [total,← Int.add_assoc,Int.add_comm]
    | trans _ _ ih ig => exact ih.trans ig
  have neg : (∀ x ∈ xs, x = negZero) ↔ (∀ y ∈ ys, y = negZero) :=
    ⟨fun h x hx => h x (perm.mem_iff.mpr hx),fun h y hy => h y (perm.mem_iff.mp hy)⟩
  unfold Correct
  simp only [neg]
  simp only [totals,perm.mem_iff]

def limit : Nat := 2^53-1

theorem exhausted (s : Sum) (count : Nat) :
    sumPreciseStep s count none = .done s.finish := rfl

theorem range_first (s : Sum) (count : Nat) (v : Value) (full : limit ≤ count) :
    sumPreciseStep s count (some v) = .closeWith .rangeError := by
  unfold sumPreciseStep
  dsimp only
  rw [ite_eq_left (show count ≥ 2^53-1 from full)]

theorem reject_nonnumeric (s : Sum) (count : Nat) (v : Value)
    (room : count < limit) (invalid : v.kind ≠ .number) :
    sumPreciseStep s count (some v) = .closeWith .typeError := by
  unfold sumPreciseStep
  dsimp only
  rw [ite_eq_right (show ¬ count ≥ 2^53-1 from Nat.not_le_of_lt room)]
  cases v <;> first | rfl | exact False.elim (invalid rfl)

theorem accepted (xs : List Number) (x : Number) (room : xs.length < limit) :
    sumPreciseStep (summary xs) xs.length (some (.number x)) =
      .requestNext (summary (xs ++ [x])) (xs ++ [x]).length := by
  rw [sumPreciseStep,ite_eq_right (show ¬ xs.length ≥ 2^53-1 from Nat.not_le_of_lt room),summary_append,List.length_append]; rfl

end Ecma262.Math.Precise
