module

public import Ecma262.CollectionCost.GroupingCostOutput

@[expose] public section

/-!
The unit is a comparison on either tree. All tree descents during
accumulation and output installation are included, starting from empty
trees. Finishing groups traverses positions in order and reverses lists,
so it makes no search comparisons. The model excludes the internal cost
of comparing individual keys, rotations, list operations, allocation, GC,
array property definition and execution of callbacks or iterator methods.
In particular this is no bound on user code.

The per-input mean charges *all* output insertions back to the input
items. An arbitrary sample may contain multiple calls and gives each
item unit weight. The scale parameter can be either the output map size
or the input length, since both bound the size at every step. Schedules
are unbounded mathematical data. The runtime theorem separately retains
the actual iterator limit.
-/
namespace Ecma262.CollectionCost.GroupingCost
open ValueDomain

theorem scaled_small (a : Nat) (positive : 0 < a) :
    Small (fun n => a * Index.ceiling n) := by
  intro k hk
  obtain ⟨b,cap⟩ := Index.ceiling_small (a*k) (Nat.mul_pos positive hk)
  refine ⟨b,fun n hn => ?_⟩
  change a * Index.ceiling n * k < n
  rw [Nat.mul_comm a,Nat.mul_assoc]
  exact cap n hn

theorem Schedule.amortized (s : Schedule) {n : Nat} (large : s.size ≤ n) :
    s.comparisons ≤ s.rows.length * (5 * Index.ceiling n) := by
  rw [← Nat.mul_assoc,Nat.mul_comm _ 5]
  have small := s.smaller
  exact Nat.le_trans s.bound (Nat.mul_le_mul (by omega) (ceiling_mono large))

/-- A uniform little-o(n²) bound for the complete chain, even for
adversarial keys and arbitrary group multiplicities. -/
theorem subquadratic (k : Nat) (positive : 0 < k) :
    ∃ threshold, ∀ s : Schedule, threshold ≤ s.rows.length →
      s.comparisons * k < s.rows.length * s.rows.length := by
  obtain ⟨b,h⟩ := scaled_small 5 (by decide) k positive
  refine ⟨b+1,fun s large => ?_⟩
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right k (s.amortized s.smaller))
  rw [Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (h _ (by omega)) (by omega)

abbrev Sample (n : Nat) := List {s : Schedule // s.size ≤ n}

variable {n : Nat}

def ticks (qs : Sample n) := (qs.map fun q => q.val.comparisons).sum
def items (qs : Sample n) := (qs.map fun q => q.val.rows.length).sum

theorem total (qs : Sample n) : ticks qs ≤ items qs * (5 * Index.ceiling n) := by
  induction qs with
  | nil => simp [ticks,items]
  | cons q qs ih =>
    change q.val.comparisons + ticks qs ≤ (q.val.rows.length + items qs) * _
    rw [Nat.add_mul]
    exact Nat.add_le_add (q.val.amortized q.property) ih

noncomputable def mean (qs : Sample n) : Real :=
  Real.divide (Real.ofInt (ticks qs)) (Real.ofInt (max 1 (items qs) : Nat))
    (Real.ofInt_nonzero (by omega))

theorem mean_exact (qs : Sample n) :
    mean qs * Real.ofInt (items qs) = Real.ofInt (ticks qs) := by
  by_cases empty : items qs = 0
  · have none := total qs
    rw [empty,Nat.zero_mul] at none
    rw [Nat.eq_zero_of_le_zero none,empty,Int.natCast_zero]
    exact Real.mul_zero _
  unfold mean
  simp only [Nat.max_eq_right (show 1 ≤ items qs by omega)]
  exact Real.divide_mul ..

theorem mean_floor (qs : Sample n) :
    (mean qs).floor = ↑(ticks qs / max 1 (items qs) : Nat) := by
  rw [Int.natCast_ediv]
  exact Real.rational_floor (by omega) (Real.divide_mul ..)

theorem mean_bound (qs : Sample n) :
    mean qs ≤ Real.ofInt ((5 * Index.ceiling n : Nat) : Int) := by
  have upper := Nat.le_trans (total qs) (Nat.mul_le_mul_right _ (Nat.le_max_right 1 (items qs)))
  have pos : 0 < Real.ofInt (max 1 (items qs) : Nat) := (Real.ofInt_lt 0 _).mpr (by omega)
  rw [← Real.mul_le_iff pos,Real.ofInt_product]
  unfold mean
  rw [Real.divide_mul,Real.ofInt_le,Int.mul_comm,← Int.natCast_mul]
  omega

abbrev Workload := (n : Nat) → Sample n

noncomputable def average (w : Workload) : Average where
  time n := mean (w n)
  nonnegative n := by rw [← Real.floor_spec,mean_floor]; exact Int.natCast_nonneg _

theorem sublinear (w : Workload) : Sublinear (average w) := by
  rw [floor_iff]
  intro k positive
  obtain ⟨b,h⟩ := scaled_small 5 (by decide) k positive
  refine ⟨b,fun n hn => ?_⟩
  change (mean (w n)).floor.toNat * k < n
  rw [mean_floor,Int.toNat_natCast]
  have cap := Nat.le_trans (total (w n))
    (Nat.mul_le_mul_right _ (Nat.le_max_right 1 (items (w n))))
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right k (Nat.div_le_of_le_mul cap)) (h n hn)

end Ecma262.CollectionCost.GroupingCost
