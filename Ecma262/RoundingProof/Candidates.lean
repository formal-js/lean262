module

public import Ecma262.RoundingProof.Signed

@[expose] public section

namespace Ecma262.Number.Rounding

set_option exponentiation.threshold 2200

/-- The mathematical selection set directly in terms of the draft's
significand and exponent bounds. A shift s measures exponent −1074+s.
Coordinates x, including the two extra endpoints, are in 2⁻¹⁰⁷⁴ units. -/
def Candidate (x : Int) (m : Nat) : Prop :=
  (x = 0 ∧ m = 0) ∨ ∃ neg : Bool,
    (0 < m ∧ m < 2^52 ∧ x = signed neg m) ∨
    (2^52 ≤ m ∧ m < 2^53 ∧ ∃ s : Nat, s ≤ 2045 ∧ x = signed neg (m * 2^s)) ∨
    (m = 2^53 ∧ x = signed neg (2^1024 * scale))

theorem candidate_of_rank (k : Int) (hk : k.natAbs ≤ limit) :
    Candidate (coordinate k) (significand k.natAbs) := by
  let neg := decide (k < 0)
  let i := k.natAbs
  change Candidate (signed neg (grid i)) (significand i)
  change i ≤ limit at hk
  by_cases top : i = limit
  · refine .inr ⟨neg,.inr (.inr ?_)⟩
    rw [top,grid_limit]
    exact ⟨by simp [significand],rfl⟩
  unfold significand grid
  rw [ite_eq_right top]
  by_cases small : i / 2^52 = 0
  · rw [ite_eq_left small,ite_eq_left small]
    by_cases zero : i = 0
    · exact .inl (by simp [signed,zero])
    exact .inr ⟨neg,.inl ⟨by omega,by omega,rfl⟩⟩
  rw [ite_eq_right small,ite_eq_right small]
  unfold limit at hk top
  exact .inr ⟨neg,.inr (.inl ⟨by omega,by omega,i/2^52-1,by omega,rfl⟩)⟩

theorem signed_rank (neg : Bool) (i : Nat) :
    (signed neg i).natAbs = i ∧ coordinate (signed neg i) = signed neg (grid i) := by
  cases neg
  · simp [coordinate,signed]
    omega
  by_cases h : i = 0
  · simp [coordinate,signed,h,grid_zero]
  simp [coordinate,signed,Nat.pos_of_ne_zero h]

theorem candidate_iff (x : Int) (m : Nat) :
    Candidate x m ↔ ∃ k : Int, k.natAbs ≤ limit ∧ coordinate k = x ∧ significand k.natAbs = m := by
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨neg,⟨_,hi,rfl⟩ | ⟨lo,hi,s,hs,rfl⟩ | ⟨rfl,rfl⟩⟩)
    · exact ⟨0, by decide⟩
    · refine ⟨signed neg m,?_⟩
      rw [(signed_rank neg m).1,(signed_rank neg m).2]
      have h : m ≠ limit := by unfold limit; omega
      simp [grid,significand,h,Nat.div_eq_of_lt hi]
      unfold limit
      omega
    · let i := s * 2^52 + m
      refine ⟨signed neg i,?_⟩
      rw [(signed_rank neg i).1,(signed_rank neg i).2,grid_block s m (.inr lo) (by omega)]
      have h : i < limit := by unfold limit i; omega
      refine ⟨Nat.le_of_lt h,rfl,?_⟩
      unfold significand
      rw [ite_eq_right (Nat.ne_of_lt h)]
      unfold i
      split <;> omega
    · refine ⟨signed neg limit,?_⟩
      rw [(signed_rank neg limit).1,coordinate_limit]
      exact ⟨Nat.le_refl _,rfl,by simp [significand]⟩
  · rintro ⟨k,hk,rfl,rfl⟩
    exact candidate_of_rank k hk

theorem coordinate_injective {j k : Int} (h : coordinate j = coordinate k) : j = k := by
  have same : grid j.natAbs = grid k.natAbs := by
    simp only [coordinate,signed,decide_eq_true_eq] at h
    split at h <;> split at h <;> omega
  have eq : j.natAbs = k.natAbs := by
    by_cases lt : j.natAbs < k.natAbs
    · have := grid_strict lt
      omega
    by_cases gt : k.natAbs < j.natAbs
    · have := grid_strict gt
      omega
    omega
  by_cases zero : k.natAbs = 0
  · omega
  have positive := grid_strict (Nat.pos_of_ne_zero zero)
  rw [grid_zero] at positive
  simp only [coordinate,signed,decide_eq_true_eq,eq] at h
  split at h <;> split at h <;> omega

end Ecma262.Number.Rounding
