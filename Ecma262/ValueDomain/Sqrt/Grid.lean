module

public import Ecma262.ValueDomain.Sqrt.Real

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.ValueDomain.Real
open Number (scale)
set_option exponentiation.threshold 2200

theorem boundary_nonneg (i : Nat) : 0 ≤ boundary i := by
  change boundary 0 ≤ boundary i
  rw [boundary_le]
  exact Int.natCast_nonneg _

theorem classifier_nonneg {x : Real} (p : 0 ≤ x) : 0 ≤ x.classifier := by
  have h : 0 ≤ x.halves := (boundary_le 0 x).mp p
  unfold classifier
  split <;> omega

theorem boundary_scale (a : Int) : boundary a * ofInt (2 * (scale:Int)) = ofInt a := by
  rw [boundary_mul,ofInt,ofTicks]
  rw [← Int.mul_assoc,Int.mul_comm a 2,Int.mul_assoc]

private theorem sq_scale (x t : Real) : (x*x)*(t*t) = (x*t)*(x*t) := by
  rw [← mul_assoc,mul_assoc x x,mul_comm x t,← mul_assoc, mul_assoc (x*t),mul_comm t x]

/-- Comparisons against arbitrary half-tick boundaries are exact integer
comparisons against squares. The factor 4 comes from half-tick units. -/
theorem classifier_square {x : Real} {u : Nat} (p : 0 ≤ x) (sq : x*x = ofTicks u)
    (i : Nat) :
    (x.classifier.toNat < 2*i ↔ 4*(u*scale) < i^2) ∧
    (x.classifier.toNat = 2*i ↔ 4*(u*scale) = i^2) ∧
    (2*i < x.classifier.toNat ↔ i^2 < 4*(u*scale)) := by
  let d := ofInt (2*(scale:Int))
  have pd : 0 < d := (ofInt_lt 0 _).mpr (Int.mul_pos (by decide) scale_pos)
  have pp := mul_pos pd pd
  have left : x*x*(d*d) = ofInt (↑(4*(u*scale) : Nat)) := by
    rw [sq,show d = ofInt (2*(scale:Int)) from rfl,ofInt_product,ofTicks,boundary_mul,ofInt,ofTicks]
    apply congrArg boundary
    simp only [Int.natCast_mul]
    grind
  have right : boundary i * boundary i * (d*d) = ofInt (↑(i^2:Nat)) := by
    rw [sq_scale,show d = ofInt (2*(scale:Int)) from rfl,boundary_scale,ofInt_product]
    simp [Nat.pow_two]
  have lo : x < boundary i ↔ 4*(u*scale) < i^2 := by
    rw [← sq_lt_sq_iff p (boundary_nonneg _),← mul_lt_iff pp,left,right,ofInt_lt]
    exact Int.ofNat_lt
  have hi : boundary i < x ↔ i^2 < 4*(u*scale) := by
    rw [← sq_lt_sq_iff (boundary_nonneg _) p,← mul_lt_iff pp,right,left,ofInt_lt]
    exact Int.ofNat_lt
  rw [← classifier_lt] at lo
  rw [← classifier_gt] at hi
  have := classifier_nonneg p
  omega

theorem classifier_floor_root {x : Real} {u : Nat} (p : 0 ≤ x) (sq : x*x = ofTicks u) :
    x.classifier.toNat / 4 = (u*scale).sqrt := by
  let r := u*scale
  have bottom := Nat.sqrt_le r
  have top := Nat.lt_succ_sqrt r
  have e (k : Nat) : (2*k)^2 = 4*(k*k) := by grind
  have l := (classifier_square p sq (2*r.sqrt)).1
  rw [e] at l
  change x.classifier.toNat / 4 = r.sqrt
  change x.classifier.toNat < 2*(2*r.sqrt) ↔ 4*r < 4*(r.sqrt*r.sqrt) at l
  have up := (classifier_square p sq (2*r.sqrt.succ)).1
  rw [e] at up
  have lt : x.classifier.toNat < 2*(2*r.sqrt.succ) :=
    up.mpr (Nat.mul_lt_mul_of_pos_left top (by decide))
  omega

end Ecma262.ValueDomain.Real

namespace Ecma262.ValueDomain.SquareRoot
open Number Number.Rounding

/-- Turn a chosen grid rank into a value, including saturation. The
existing implementation rounds that grid point once more, which cannot
change the selected value. -/
theorem round_grid (k : Nat) :
    roundTicks false (grid k) 1 (by decide) =
    if h : k < limit then .finite false ⟨k,h⟩ else .inf false := by
  split
  next h => exact round_ticks_identity false ⟨k,h⟩
  next h =>
    rw [roundTicks_inf_iff,Nat.mul_one]
    have := grid_mono (show limit ≤ k by omega)
    have := grid_mono (show limit-1 ≤ limit by omega)
    omega

def next (r s : Nat) : Nat :=
  let step := 2^s
  let q := r.sqrt / step
  let m := ((2*q+1)*step)^2
  if 4*r > m ∨ (4*r = m ∧ q%2 = 1) then q+1 else q

theorem next_range (r : Nat) :
    let s := r.sqrt.log2 - 52
    (s = 0 ∨ 2^52 ≤ next r s) ∧ next r s ≤ 2^53 := by
  have h := significand_range r.sqrt
  simp only [next] at *
  split <;> omega

theorem round_midpoint {x : Real} {u : Nat} (p : 0 ≤ x) (sq : x*x = Real.ofTicks u)
    (s : Nat) :
    roundEven x.classifier.toNat (4*2^s) = next (u*scale) s := by
  let r := u*scale
  let t := 2^s
  let q := r.sqrt / t
  let c := x.classifier.toNat
  have floor : c/4 = r.sqrt := Real.classifier_floor_root p sq
  have div : c/(4*t) = q := by rw [← Nat.div_div_eq_div_mul,floor]
  have split : 4*t*q + c%(4*t) = c := by rw [← div,Nat.div_add_mod]
  have midpoint : 2*((2*q+1)*t) = 4*t*q + 2*t := by grind
  have ⟨_,eq,gt⟩ := Real.classifier_square p sq ((2*q+1)*t)
  change c = 2*((2*q+1)*t) ↔ 4*r = ((2*q+1)*t)^2 at eq
  change 2*((2*q+1)*t) < c ↔ ((2*q+1)*t)^2 < 4*r at gt
  change roundEven c (4*t) =
    if 4*r > ((2*q+1)*t)^2 ∨ (4*r = ((2*q+1)*t)^2 ∧ q%2=1) then q+1 else q
  simp only [roundEven,div]
  split <;> split <;> omega

theorem round_root {x : Real} {u : Nat} (p : 0 ≤ x) (sq : x*x = Real.ofTicks u) :
    let r := u*scale
    let s := r.sqrt.log2 - 52
    roundTicks false (next r s * 2^s) 1 (by decide) = x.toNumber := by
  intro r s
  have range := next_range r
  have nonneg := Real.classifier_nonneg p
  have a : x.classifier.natAbs = x.classifier.toNat := by omega
  have sign : decide (x.classifier < 0) = false := by simp [Int.not_lt_of_ge nonneg]
  rw [← grid_block s _ range.1 range.2,round_grid,Real.toNumber,sign,a]
  have e : rank x.classifier.toNat 4 = s*2^52 + next r s := by
    simp only [rank,Real.classifier_floor_root p sq,round_midpoint p sq]
    rfl
  change _ = if h : rank x.classifier.toNat 4 < limit then
    Number.finite false ⟨rank x.classifier.toNat 4,h⟩ else Number.inf false
  rw [e]

end Ecma262.ValueDomain.SquareRoot
