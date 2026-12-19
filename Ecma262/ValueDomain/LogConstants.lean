module

public import Ecma262.ValueDomain.LogConstants.Exp

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.ValueDomain.LogConstants
open Real Number.Rounding
set_option exponentiation.threshold 2200

/-- The reciprocal is taken *before* binary64 rounding. -/
theorem log2e : Math.constant .log2e = (Real.log2 Real.e e_positive).toNumber := by
  rw [Real.log2,logBase,ln_e]
  exact reciprocal_ln2

theorem log10e : Math.constant .log10e = (Real.log10 Real.e e_positive).toNumber := by
  rw [Real.log10,logBase,ln_e]
  exact reciprocal_ln10

/-- Certify that each midpoint is an exact dyadic with the supplied
denominator, then bound the two logarithms strictly on either side
of 1. This locates e without assuming a decimal expansion of e. -/
def eFits (m : Magnitude) (d n : Nat) : Bool :=
  let l := grid (m.val-1)+grid m.val
  let h := grid m.val+grid (m.val+1)
  let a := l*d/unit
  let b := h*d/unit
  decide (0 < m.val ∧ 0 < d ∧ d < a ∧ d < b ∧ a*unit = l*d ∧ b*unit = h*d ∧
    d ≤ lower d a n ∧ d ≤ upper d a n ∧ d ≤ lower d b n ∧ d ≤ upper d b n ∧
    2^n*(upper d a n-d) < d ∧ upper d b n < 2^n*(lower d b n-d))

theorem endpoint {i a d : Nat} (p : 0 < d) (gt : d < a) (e : a * unit = i * d) :
    1 < boundary i ∧ boundary i * ofInt d = ofInt a := by
  have pu : 0 < ofInt unit := (ofInt_lt 0 _).mpr unit_positive
  have h : boundary i * ofInt d = ofInt a := by
    apply cancel (ne_of_pos pu)
    rw [mul_assoc,mul_comm (ofInt d),← mul_assoc,scaled_boundary,ofInt_product,ofInt_product,
        ← Int.natCast_mul,← Int.natCast_mul,e]
  refine ⟨?_,h⟩
  rw [← mul_lt_iff (nat_pos p),one_mul,h,ofInt_lt]
  exact Int.ofNat_lt.mpr gt

theorem e_certified {m : Magnitude} {d n : Nat} (h : eFits m d n = true) :
    Real.e.toNumber = .finite false m := by
  simp only [eFits,decide_eq_true_eq] at h
  obtain ⟨nz,p,ag,bg,ae,be,al,au,bl,bu,lo,hi⟩ := h
  obtain ⟨ga,ra⟩ := endpoint p ag ae
  obtain ⟨gb,rb⟩ := endpoint p bg be
  have pa := lt_trans zero_lt_one ga
  have pb := lt_trans zero_lt_one gb
  have low := (logarithm n pa ga p (.inr ra.symm) (.inr ra) al au).2
  have high := (logarithm n pb gb p (.inr rb.symm) (.inr rb) bl bu).1
  apply interior nz
  · rw [← ln_lt pa e_positive,ln_e,← mul_lt_iff (nat_pos p),one_mul]
    exact lt_of_le_of_lt low ((ofInt_lt ..).mpr (Int.ofNat_lt.mpr lo))
  rw [← ln_lt e_positive pb,ln_e,← mul_lt_iff (nat_pos (Nat.lt_of_lt_of_le p bu)),one_mul]
  exact lt_of_lt_of_le ((ofInt_lt ..).mpr (Int.ofNat_lt.mpr hi)) high

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem e_fits : eFits 0x4005bf0a8b145769 (2^160) 68 = true := by decide +kernel

theorem e_constant : Math.constant .e = Real.e.toNumber := (e_certified e_fits).symm

end Ecma262.ValueDomain.LogConstants
