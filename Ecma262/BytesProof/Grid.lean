module

public import Ecma262.Bytes
public import Ecma262.RoundingProof

@[expose] public section

namespace Ecma262.Buffer.Format
open Number
set_option exponentiation.threshold 2200

/-- Number of bit patterns in each exponent block. -/
def block (f : Format) := 2^f.fractionBits

/-- The leading bit is implicit for normals and absent for subnormals.
The first rank of the all-ones exponent block serves as the finite
overflow comparison endpoint, before it is converted to infinity. -/
def coefficient (f : Format) (r : Nat) : Nat :=
  if r / f.block = 0 then r % f.block else f.block + r % f.block

/-- Unsigned coordinate in units of the least positive binary64
subnormal. This definition uses the actual exponent and fraction fields.
Comparisons only use ranks from zero through f.infinity. -/
def grid (f : Format) (r : Nat) := f.coefficient r * 2^(f.shift + (r / f.block - 1))

theorem grid_zero (f : Format) : f.grid 0 = 0 := by cases f <;> decide
theorem infinity_lt (f : Format) : f.infinity < f.signBit := by cases f <;> decide
theorem infinity_pos (f : Format) : 0 < f.infinity := by cases f <;> decide
theorem signBit_pos (f : Format) : 0 < f.signBit := Nat.lt_trans f.infinity_pos f.infinity_lt

theorem grid_infinity (f : Format) :
    f.grid f.infinity = (match f with
      | .binary16 => 2^16
      | .binary32 => 2^128
      | .binary64 => 2^1024) * scale := by
  cases f <;> decide

theorem parity (f : Format) (r : Nat) : f.coefficient r % 2 = r % 2 := by
  by_cases zero : r / f.block = 0 <;> simp only [coefficient,zero,ite_true,ite_false] <;>
    cases f <;> simp only [block,fractionBits] <;> omega

theorem grid_block (f : Format) (s q : Nat) (lo : s = 0 ∨ f.block ≤ q)
    (hi : q ≤ 2*f.block) :
    f.grid (s*f.block+q) = q * 2^(f.shift+s) := by
  unfold grid coefficient
  by_cases small : q < f.block
  · have sz : s = 0 := by omega
    simp [sz,Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small]
  by_cases top : q = 2*f.block
  · have exp : (s*f.block+q) / f.block = s+2 := by
      cases f <;> simp only [block,fractionBits] at * <;> omega
    have frac : (s*f.block+q) % f.block = 0 := by
      cases f <;> simp only [block,fractionBits] at * <;> omega
    rw [exp,frac,ite_eq_right (by omega),Nat.add_zero,show s+2-1 = s+1 by omega,
      ← Nat.add_assoc,Nat.pow_succ,top]
    ac_rfl
  have exp : (s*f.block+q) / f.block = s+1 := by
    cases f <;> simp only [block,fractionBits] at * <;> omega
  have frac : f.block + (s*f.block+q) % f.block = q := by
    cases f <;> simp only [block,fractionBits] at * <;> omega
  rw [exp,ite_eq_right (by omega),frac,Nat.add_sub_cancel]

theorem grid_step (f : Format) (r : Nat) :
    f.grid (r+1) = f.grid r + 2^(f.shift + (r/f.block-1)) := by
  let s := r/f.block-1
  let q := r-s*f.block
  have bounds : r = s*f.block+q ∧ (s = 0 ∨ f.block ≤ q) ∧ q < 2*f.block := by
    unfold q s
    cases f <;> simp only [block,fractionBits] <;> omega
  obtain ⟨shape,lo,hi⟩ := bounds
  have lower : f.grid r = q*2^(f.shift+s) := by
    exact (congrArg f.grid shape).trans (f.grid_block _ _ lo (by omega))
  have upper : f.grid (r+1) = (q+1)*2^(f.shift+s) := by
    rw [show r+1 = s*f.block+(q+1) by omega]
    exact f.grid_block _ _ (by omega) hi
  rw [lower,upper,Nat.add_mul,Nat.one_mul]

theorem grid_strict (f : Format) {i j : Nat} (h : i < j) : f.grid i < f.grid j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [grid_step]
    have pos : 0 < 2^(f.shift+(j/f.block-1)) := Nat.pow_pos (by decide)
    by_cases eq : i = j
    · rw [eq]; omega
    have := ih (by omega)
    omega

theorem grid_mono (f : Format) {i j : Nat} (h : i ≤ j) : f.grid i ≤ f.grid j := by
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (f.grid_strict lt)

end Ecma262.Buffer.Format
