module

public import Ecma262.ValueDomain.Arithmetic

@[expose] public section

namespace Ecma262.ValueDomain.Real.Algebra
noncomputable section

/- Scoped instances expose the existing mathematical operations to the
kernel-checked ring normalizer. Numerals are the same integer embedding
used for ECMAScript's mathematical values, including 0 and 1. -/
scoped instance : NatCast Real where natCast n := ofInt n
scoped instance (n : Nat) : OfNat Real n where ofNat := ofInt n
scoped instance : IntCast Real where intCast := ofInt
scoped instance : SMul Nat Real where smul n a := ofInt n * a
scoped instance : SMul Int Real where smul n a := ofInt n * a
scoped instance : HPow Real Nat Real where hPow x n := Nat.rec (1:Real) (fun _ a => a*x) n

scoped instance : Lean.Grind.CommRing Real where
  add_zero := Real.add_zero
  add_comm := Real.add_comm
  add_assoc := Real.add_assoc
  mul_assoc := Real.mul_assoc
  mul_one := Real.mul_one
  one_mul := Real.one_mul
  left_distrib := mul_add
  right_distrib := add_mul
  zero_mul := Real.zero_mul
  mul_zero := Real.mul_zero
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := ofInt_add n 1
  neg_add_cancel := neg_add
  sub_eq_add_neg := Real.sub_eq_add_neg
  neg_zsmul i a := by
    change ofInt (-i) * a = -(ofInt i * a)
    rw [ofInt_neg,neg_mul]
  intCast_neg := ofInt_neg
  mul_comm := Real.mul_comm

scoped instance : Std.IsLinearOrder Real where
  le_refl := Real.le_refl
  le_trans _ _ _ := Real.le_trans
  le_antisymm _ _ := Real.le_antisymm
  le_total a b := by
    rcases trichotomy a b with h|rfl|h
    · exact .inl (.inl h)
    · exact .inl (Real.le_refl _)
    exact .inr (.inl h)

scoped instance : Std.LawfulOrderLT Real where
  lt_iff _ _ := ⟨fun h => ⟨.inl h,(lt_iff_not_le ..).mp h⟩,fun h => (lt_iff_not_le ..).mpr h.2⟩

scoped instance : Lean.Grind.OrderedRing Real where
  add_le_left_iff c := (add_le_add_iff _ _ c).symm
  zero_lt_one := Real.zero_lt_one
  mul_lt_mul_of_pos_left := by
    intro a b c h p
    rw [mul_comm c,mul_comm c]
    exact mul_lt_mul_pos h p
  mul_lt_mul_of_pos_right := mul_lt_mul_pos

end
end Ecma262.ValueDomain.Real.Algebra
