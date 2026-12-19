module

public import Ecma262.RoundingProof.Candidates

@[expose] public section

namespace Ecma262.Number
open Rounding
set_option exponentiation.threshold 2200

/-- For any rational a/d, the chosen candidate wins against every
different candidate in the mathematical set from The Number Type.
No comparison candidate here needs to be supplied as a bit pattern. -/
theorem nearest_even (a : Int) (d : Nat) (hd : 0 < d) :
    ∃ k : Int, Candidate (coordinate k) (significand k.natAbs) ∧
      materialize (a * scale) k =
        roundTicks (decide (a < 0)) (a.natAbs * scale) d hd ∧
      ∀ (x : Int) (m : Nat), Candidate x m → x ≠ coordinate k →
        let chosen := (a * scale - coordinate k * d).natAbs
        let other := (a * scale - x * d).natAbs
        chosen < other ∨ (chosen = other ∧ significand k.natAbs % 2 = 0 ∧ m % 2 = 1) := by
  obtain ⟨_,k,best,out⟩ := rational_correct a d hd
  refine ⟨k,candidate_of_rank k best.1,out,?_⟩
  intro x m candidate different
  obtain ⟨j,hj,rfl,rfl⟩ := (candidate_iff x m).mp candidate
  exact best.2 j hj (fun eq => different (congrArg coordinate eq))

theorem Rounding.distance_scaled (n d k c : Nat) :
    distance (n*c) (d*c) k = distance n d k * c := by
  unfold distance
  rw [← Nat.mul_assoc,Nat.add_mul,Nat.sub_mul,Nat.sub_mul]

theorem Rounding.Best.scaled {n d r c : Nat} (h : Best n d r) (hc : 0 < c) :
    Best (n*c) (d*c) r := by
  refine ⟨h.1,?_⟩
  intro k hk ne
  rw [distance_scaled,distance_scaled]
  rcases h.2 k hk ne with lt | ⟨eq,a,b⟩
  · exact .inl (Nat.mul_lt_mul_of_pos_right lt hc)
  · exact .inr ⟨congrArg (· * c) eq,a,b⟩

theorem roundTicks_scaled (neg : Bool) (n d c : Nat) (hd : 0 < d) (hc : 0 < c) :
    roundTicks neg (n*c) (d*c) (Nat.mul_pos hd hc) = roundTicks neg n d hd := by
  have eq := (rank_best (n*c) (d*c) (Nat.mul_pos hd hc)).unique ((rank_best n d hd).scaled hc)
  change (if h : rank (n*c) (d*c) < limit then finite neg ⟨rank (n*c) (d*c),h⟩ else inf neg) =
      (if h : rank n d < limit then finite neg ⟨rank n d,h⟩ else inf neg)
  split <;> split
  · exact congrArg (finite neg) (Fin.ext (by simp only; omega))
  · omega
  · omega
  · rfl

theorem rational_independent (a b : Int) (d e : Nat) (hd : 0 < d) (he : 0 < e)
    (equal : a * e = b * d) :
    roundTicks (decide (a < 0)) (a.natAbs * scale) d hd =
      roundTicks (decide (b < 0)) (b.natAbs * scale) e he := by
  have sign : a < 0 ↔ b < 0 := by
    have pos : 0 < (e : Int) := by omega
    have pos' : 0 < (d : Int) := by omega
    constructor
    · intro ha
      have neg := Int.mul_neg_of_neg_of_pos ha pos
      rw [equal] at neg
      exact Int.lt_of_not_ge (fun h => Int.not_le_of_gt neg (Int.mul_nonneg h (Int.le_of_lt pos')))
    · intro hb
      have neg := Int.mul_neg_of_neg_of_pos hb pos'
      rw [← equal] at neg
      exact Int.lt_of_not_ge (fun h => Int.not_le_of_gt neg (Int.mul_nonneg h (Int.le_of_lt pos)))
  have abs := congrArg Int.natAbs equal
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at abs
  rw [← roundTicks_scaled _ _ _ _ hd he,← roundTicks_scaled _ (b.natAbs * scale) _ _ he hd,
    Nat.mul_right_comm a.natAbs scale,abs,Nat.mul_right_comm b.natAbs d]
  simp only [sign,Nat.mul_comm d e]

end Ecma262.Number
