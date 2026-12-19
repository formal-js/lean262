module

public import Ecma262.BytesProof.Nearest

@[expose] public section

namespace Ecma262.Buffer.Format
open Number
set_option exponentiation.threshold 2200

theorem binary64_grid (r : Nat) : binary64.grid r = Rounding.grid r := by
  unfold grid coefficient Rounding.grid
  by_cases zero : r / binary64.block = 0
  · rw [ite_eq_left zero]
    change r / 2^52 = 0 at zero
    rw [ite_eq_left zero]
    change r % 2^52 * 2^(0+(r / 2^52 - 1)) = r
    rw [Nat.mod_eq_of_lt (show r < 2^52 by omega),zero]
    simp
  · rw [ite_eq_right zero]
    change ¬ r / 2^52 = 0 at zero
    rw [ite_eq_right zero]
    simp only [shift,Nat.zero_add]
    rfl

theorem binary64_ticks (m : Magnitude) : binary64.grid m.val = ticks m :=
  binary64_grid m.val

/-- Left-normalize the shorter significand exactly. The exponent range
leaves enough room even for the smallest binary16/binary32 subnormal. -/
theorem widen_short (q s : Nat) (small : q < 2^52) (low : 52 ≤ s) (high : s ≤ 2045) :
    ∃ m : Magnitude, ticks m = q*2^s := by
  by_cases zero : q = 0
  · exact ⟨0,by rw [zero,Nat.zero_mul]; rfl⟩
  let k := 52-q.log2
  have lt := (Nat.log2_lt zero).mpr small
  have lower := Nat.log2_self_le zero
  have upper := (Nat.log2_lt zero).mp (Nat.lt_succ_self _)
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  have lo : 2^52 ≤ q*2^k := by
    have h := Nat.mul_le_mul_right (2^k) lower
    rwa [← Nat.pow_add,show q.log2+k = 52 by unfold k; omega] at h
  have hi : q*2^k < 2^53 := by
    have h := Nat.mul_lt_mul_of_pos_right upper pos
    rwa [← Nat.pow_add,show q.log2+1+k = 53 by unfold k; omega] at h
  let rank := (s-k)*2^52+q*2^k
  have bound : rank < 2047*2^52 := by unfold rank; omega
  refine ⟨⟨rank,bound⟩,?_⟩
  change Rounding.grid ((s-k)*2^52+q*2^k) = _
  rw [Rounding.grid_block (s-k) _ (.inr lo) (by omega),Nat.mul_assoc,← Nat.pow_add,
    show k+(s-k)=s by unfold k; omega]

theorem exact_grid (f : Format) {r : Nat} (finite : r < f.infinity) :
    ∃ m : Magnitude, ticks m = f.grid r := by
  by_cases wide : f = binary64
  · subst f
    exact ⟨⟨r,finite⟩,(binary64_grid r).symm⟩
  apply widen_short
  · unfold coefficient
    split <;> cases f <;> simp only [block,fractionBits] <;> first | contradiction | omega
  · cases f <;> simp only [shift] <;> first | contradiction | omega
  · cases f <;> simp only [infinity,maxExponent,shift,block,fractionBits] at * <;>
      first | contradiction | omega

/-- Widening a finite bit pattern to binary64 never rounds away any
information, including the sign of zero. -/
theorem exact_widen (f : Format) {r : Nat} (finite : r < f.infinity) (neg : Bool) :
    ∃ m : Magnitude, ticks m = f.grid r ∧
      roundTicks neg (f.grid r) 1 (by decide) = .finite neg m := by
  obtain ⟨m,eq⟩ := f.exact_grid finite
  exact ⟨m,eq,by rw [← eq]; exact round_ticks_identity neg m⟩

end Ecma262.Buffer.Format
