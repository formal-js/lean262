module

public import Ecma262.Number

@[expose] public section

namespace Ecma262.Number

theorem exact_grid (n d : Nat) (hd : 0 < d) : roundEven (n*d) d = n := by
  simp [roundEven, Nat.mul_div_cancel n hd, Nat.mul_mod_left]; omega

theorem normal_log (f e : Nat) (h : f < 2^52) :
    ((2^52 + f) * 2^e).log2 = 52 + e := by
  have he : 0 < 2^e := Nat.pow_pos (by decide)
  have hn : 0 < (2^52 + f) * 2^e := Nat.mul_pos (by omega) he
  apply (Nat.log2_eq_iff (Nat.ne_of_gt hn)).mpr
  constructor
  · rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [show 52 + e + 1 = 53 + e by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by omega) he

theorem rank_ticks (m : Magnitude) :
    let k := (ticks m).log2 - 52
    k * 2^52 + roundEven (ticks m) (2^k) = m.val := by
  have e := Nat.div_add_mod m.val (2^52)
  have f := Nat.mod_lt m.val (show 0 < 2^52 by decide)
  simp only [ticks]
  split
  next h =>
    have l : m.val.log2 < 52 := by
      by_cases hz : m.val = 0
      · rw [hz]; decide
      exact (Nat.log2_lt hz).mpr (by omega)
    rw [show m.val.log2 - 52 = 0 by omega]
    simp [roundEven]; omega
  next h =>
    rw [normal_log _ _ f, Nat.add_sub_cancel_left, exact_grid _ _ (Nat.pow_pos (by decide))]
    omega

theorem round_ticks_identity (s : Bool) (m : Magnitude) :
    roundTicks s (ticks m) 1 (by decide) = finite s m := by
  have eq := rank_ticks m
  simp only [roundTicks, Nat.div_one, Nat.one_mul, eq, dite_eq_left m.isLt]

theorem ticks_injective {x y : Magnitude} (h : ticks x = ticks y) : x = y := by
  have hx := round_ticks_identity false x
  rw [h, round_ticks_identity] at hx
  exact (Number.finite.inj hx).2.symm

theorem plus_zero (s : Bool) (m : Magnitude) (h : m ≠ 0) :
    add (finite s m) zero = finite s m := by
  have pos := ticks_positive m h
  have hz : ticks 0 = 0 := by decide
  cases s <;> simp [add,zero,hz,signed,pos,round_ticks_identity]
end Ecma262.Number
