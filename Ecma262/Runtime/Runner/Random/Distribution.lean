module

public import Ecma262.Runtime.Runner.Random

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Runner.Random.Distribution
open Number

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2200

/-- Exact membership in [a/d,b/d) for a nonnegative rational interval.
Compare the binary64 magnitude in units of the least subnormal. Negative
zero is equal to positive zero. Neither endpoint is rounded. -/
def inside (a b d : Nat) : Number → Bool
  | .finite false m => decide (a * scale ≤ ticks m * d ∧ ticks m * d < b * scale)
  | .finite true m => decide (ticks m = 0 ∧ a = 0 ∧ 0 < b)
  | _ => false

/-- The count is defined on the actual outputs, in stream order. -/
def count (s r k a b d : Nat) : Nat :=
  (List.finRange (2^52)).countP fun i => inside a b d (sample s r (i.val + 2^52*k))

/-- The integer ceiling of 2^52 times the endpoint a/d when d > 0. -/
def cut (a d : Nat) := (a * 2^52 + (d-1)) / d

variable {a b d : Nat}

theorem cut_le (pos : 0 < d) (a i : Nat) : cut a d ≤ i ↔ a * 2^52 ≤ i * d := by
  unfold cut
  rw [Nat.div_le_iff_le_mul pos]
  omega

theorem lt_cut (pos : 0 < d) (a i : Nat) : i < cut a d ↔ i * d < a * 2^52 := by
  rw [← Nat.not_le,cut_le pos,Nat.not_le]

theorem cut_bounds (pos : 0 < d) (a : Nat) :
    a * 2^52 ≤ cut a d * d ∧ cut a d * d < a * 2^52 + d := by
  refine ⟨(cut_le pos _ _).mp (Nat.le_refl _),?_⟩
  have upper := Nat.div_mul_le_self (a * 2^52 + (d-1)) d
  unfold cut
  omega

theorem cut_mono (le : a ≤ b) (d : Nat) : cut a d ≤ cut b d :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)

theorem on_grid (pos : 0 < d) (a b : Nat) (x : Word) :
    inside a b d (unit x) = true ↔ cut a d ≤ x.val ∧ x.val < cut b d := by
  obtain ⟨m,eq,mag⟩ := Random.exact x
  have unscale (n : Nat) : n * scale = n * 2^52 * 2^1022 := by
    rw [Nat.mul_assoc]
    rfl
  have positive : 0 < 2^1022 := by decide
  rw [eq,inside,decide_eq_true_eq,mag,Nat.mul_right_comm x.val,unscale a,unscale b,
    cut_le pos,lt_cut pos,Nat.mul_le_mul_right_iff positive]
  exact and_congr_right fun _ => by
    rw [← Nat.not_le,Nat.mul_le_mul_right_iff positive,Nat.not_le]

/-- Reindexing by the inverse permutation is valid on every full block. -/
theorem permutation (s r k : Nat) :
    ((List.finRange (2^52)).map fun i => (block s r k i).val).Perm (List.range (2^52)) := by
  let f := fun i => (block s r k i).val
  have unique : ((List.finRange (2^52)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange _)
    intro i j different same
    have agree := congrArg (locate s r k) (show block s r k i = block s r k j from Fin.ext same)
    rw [locate_block,locate_block] at agree
    exact different agree
  apply (List.perm_ext_iff_of_nodup unique List.nodup_range).mpr
  intro n
  rw [List.mem_range,List.mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (block s r k i).isLt
  · intro small
    let x : Word := ⟨n,small⟩
    exact ⟨locate s r k x,List.mem_finRange _,congrArg Fin.val (block_locate s r k x)⟩

private theorem split_range {i n : Nat} (le : i ≤ n) :
    List.range n = List.range i ++ List.range' i (n-i) := by
  rw [List.range_eq_range',List.range_eq_range']
  have join := List.range'_append (s := 0) (step := 1) (m := i) (n := n-i)
  simpa only [Nat.one_mul,Nat.zero_add,Nat.add_sub_of_le le] using join.symm

private theorem range_count {lo hi n : Nat} (order : lo ≤ hi) (bound : hi ≤ n) :
    (List.range n).countP (fun i => decide (lo ≤ i ∧ i < hi)) = hi - lo := by
  let p := fun i => decide (lo ≤ i ∧ i < hi)
  have left : (List.range lo).countP p = 0 := by
    apply List.countP_eq_zero.mpr
    intro i mem
    have less := List.mem_range.mp mem
    simp [p,Nat.not_le.mpr less]
  have right : (List.range' hi (n-hi)).countP p = 0 := by
    apply List.countP_eq_zero.mpr
    intro i mem
    obtain ⟨j,_,rfl⟩ := List.mem_range'.mp mem
    simp [p]
  have middle : (List.range' lo (hi-lo)).countP p = hi-lo := by
    refine Eq.trans (List.countP_eq_length.mpr ?_) List.length_range'
    intro i mem
    obtain ⟨j,lt,rfl⟩ := List.mem_range'.mp mem
    simp only [p,decide_eq_true_eq,Nat.one_mul]
    omega
  change (List.range n).countP p = _
  rw [split_range bound,split_range order,List.countP_append,List.countP_append,left,right,middle]
  simp

private theorem reindex {α : Type} {l : List α} {n lo hi : Nat} {f : α → Nat} {p : α → Bool}
    (perm : (l.map f).Perm (List.range n)) (order : lo ≤ hi) (bound : hi ≤ n)
    (pred : ∀ i, p i = true ↔ lo ≤ f i ∧ f i < hi) :
    l.countP p = hi - lo := by
  let q := fun i => decide (lo ≤ i ∧ i < hi)
  have eq := List.Perm.countP_eq q perm
  rw [List.countP_map] at eq
  refine Eq.trans ?_ (eq.trans (range_count order bound))
  apply List.countP_congr
  intro i _
  simp only [q,Function.comp_apply,decide_eq_true_eq,pred]

theorem count_eq (s r k : Nat) (pos : 0 < d) (order : a ≤ b) (bound : b ≤ d) :
    count s r k a b d = cut b d - cut a d := by
  have top : cut b d ≤ 2^52 := (cut_le pos _ _).mpr (by
    rw [Nat.mul_comm (2^52)]
    exact Nat.mul_le_mul_right _ bound)
  exact reindex (p := fun i : Word => inside a b d (sample s r (i.val + 2^52*k)))
    (permutation s r k) (cut_mono order d) top (fun i => by
      rw [indexed]
      exact on_grid pos a b _)

/-- Strict absolute interval discrepancy less than 1 / 2^52 after
normalizing by the block size. The two inequalities clear the positive
denominator d * 2^52, so neither side uses floating-point arithmetic. -/
theorem discrepancy (s r k : Nat) (pos : 0 < d) (order : a ≤ b) (bound : b ≤ d) :
    count s r k a b d * d < (b-a) * 2^52 + d ∧
      (b-a) * 2^52 < count s r k a b d * d + d := by
  rw [count_eq s r k pos order bound,Nat.sub_mul,Nat.sub_mul]
  have lo := cut_bounds pos a
  have hi := cut_bounds pos b
  omega

/-- Absolute error expressed with integer arithmetic. Dividing by
d * 2^52 gives the absolute error of the relative frequency. -/
def errorNumerator (s r k a b d : Nat) :=
  (((count s r k a b d * d : Nat) : Int) - (((b-a) * 2^52 : Nat) : Int)).natAbs

theorem strict (s r k : Nat) (pos : 0 < d) (order : a ≤ b) (bound : b ≤ d) :
    errorNumerator s r k a b d < d := by
  obtain ⟨left,right⟩ := discrepancy s r k pos order bound
  unfold errorNumerator
  omega

/-- Every grid-aligned interval has exactly its expected count. -/
theorem aligned (s r k : Nat) (order : a ≤ b) (bound : b ≤ 2^52) :
    count s r k a b (2^52) = b-a := by
  have exactCut (x : Nat) : cut x (2^52) = x := by
    have h := cut_bounds (by decide : 0 < 2^52) x
    omega
  rw [count_eq s r k (by decide) order bound,exactCut,exactCut]

/-- The strict constant is optimal. For any fraction m/n smaller than
one, [0,1/(n * 2^52)) reaches at least m/n times the discrepancy bound.
It contains precisely the output +0. -/
theorem sharp (s r k m n : Nat) (lt : m < n) :
    let D := n * 2^52
    count s r k 0 1 D = 1 ∧ m * D ≤ n * errorNumerator s r k 0 1 D := by
  intro D
  have big : 2^52 ≤ D := by unfold D; omega
  have pos : 0 < D := by omega
  have one : cut 1 D = 1 := by
    have low := (lt_cut pos 1 0).mpr (by simp)
    have high := (cut_le pos 1 1).mpr (by simpa using big)
    omega
  have zero := (cut_le pos 0 0).mpr (by simp)
  have hit : count s r k 0 1 D = 1 := by rw [count_eq s r k pos (by decide) pos,one]; omega
  refine ⟨hit,?_⟩
  have err : errorNumerator s r k 0 1 D = (n-1) * 2^52 := by
    unfold errorNumerator
    rw [hit,Nat.sub_mul]
    unfold D
    omega
  rw [err,Nat.mul_left_comm n (n-1)]
  exact Nat.mul_le_mul_right D (by omega)

end Ecma262.Runtime.Runner.Random.Distribution
