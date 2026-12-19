module

public import Ecma262.ValueDomain.LogConstants.Reduction
public import Ecma262.MathBoundary

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.ValueDomain.LogConstants
open Real Number.Rounding
set_option exponentiation.threshold 2200

/-- Integer-only certificate for a particular logarithm and reciprocal.
Both must lie strictly inside the appropriate midpoint intervals.
The two precision choices are parameters to the proof. -/
def fits (t d n : Nat) (m k : Magnitude) : Bool :=
  let a := lower d (t*d) n
  let b := upper d (t*d) n
  let l := 2^n*(a-d)
  let h := 2^n*(b-d)
  decide (0 < d ∧ d ≤ a ∧ d ≤ b ∧ 0 < b ∧ 0 < h ∧ 0 < l ∧ 0 < m.val ∧ 0 < k.val ∧
    (grid (m.val-1)+grid m.val)*b < l*unit ∧ h*unit < (grid m.val+grid (m.val+1))*d ∧
    (grid (k.val-1)+grid k.val)*h < d*unit ∧ b*unit < (grid k.val+grid (k.val+1))*l)

theorem certified {t d n : Nat} {m k : Magnitude} (gt : 1 < ofInt t) (p : 0 < ofInt t)
    (ok : fits t d n m k = true) :
    (ln (ofInt t) p).toNumber = .finite false m ∧
    (divide 1 (ln (ofInt t) p) (ne_of_pos (ln_positive p gt))).toNumber = .finite false k := by
  simp only [fits,decide_eq_true_eq] at ok
  obtain ⟨hd,hl,hu,hb,hh,hlo,hm,hk,ml,mh,kl,kh⟩ := ok
  have eq : ofInt (↑(t*d : Nat)) = ofInt t * ofInt d := by rw [Int.natCast_mul,ofInt_product]
  have ⟨l,u⟩ := logarithm n p gt hd (.inr eq) (.inr eq.symm) hl hu
  have ⟨l',u'⟩ := reciprocal (ln_positive p gt) l u
  exact ⟨between m hm hb hd l u ml mh,between k hk hh hlo l' u' kl kh⟩

theorem two : 0 < ofInt 2 := lt_trans zero_lt_one base_two
theorem ten : 0 < ofInt 10 := lt_trans zero_lt_one base_ten

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem fits_two :
    fits 2 (2^160) 68 0x3fe62e42fefa39ef 0x3ff71547652b82fe = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem fits_ten :
    fits 10 (2^160) 68 0x40026bb1bbb55516 0x3fdbcb7b1526e50e = true := by decide +kernel

theorem ln2 : Math.constant .ln2 = (ln (ofInt 2) two).toNumber :=
  (certified base_two two fits_two).1.symm

theorem ln10 : Math.constant .ln10 = (ln (ofInt 10) ten).toNumber :=
  (certified base_ten ten fits_ten).1.symm

theorem reciprocal_ln2 : Math.constant .log2e =
    (divide 1 (ln (ofInt 2) two) (ne_of_pos (ln_positive two base_two))).toNumber :=
  (certified base_two two fits_two).2.symm

theorem reciprocal_ln10 : Math.constant .log10e =
    (divide 1 (ln (ofInt 10) ten) (ne_of_pos (ln_positive ten base_ten))).toNumber :=
  (certified base_ten ten fits_ten).2.symm

end Ecma262.ValueDomain.LogConstants
