module

public import Ecma262.ValueDomain.Numeric

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.ValueDomain
open Memory.Waiters (Time)
open Number

def fromTime (t : Time) : Real := ⟨t.halves,t.fraction⟩

private theorem split_time (h u : Nat) (hu : 0 < u) (b : Bool) :
    (2*h+b.toNat) / (4*u) = h / (2*u) ∧
    (2*h+b.toNat) % (4*u) = 2*(h%(2*u))+b.toNat := by
  have rem := Nat.mod_lt h (show 0 < 2*u by omega)
  have r : 2*(h%(2*u))+b.toNat < 4*u := by have := b.toNat_le; omega
  have e : 2*h+b.toNat = 4*u*(h/(2*u)) + (2*(h%(2*u))+b.toNat) := by
    rw [show 4*u*(h/(2*u)) = 2*(2*u*(h/(2*u))) by simp only [← Nat.mul_assoc]]
    have := Nat.div_add_mod h (2*u)
    omega
  rw [e,Nat.mul_add_div (by omega),Nat.mul_add_mod,Nat.div_eq_of_lt r,Nat.mod_eq_of_lt r,
    Nat.add_zero]
  exact ⟨rfl,rfl⟩

private theorem time_even (h u : Nat) (hu : 0 < u) (b : Bool) :
    roundEven (2*h+b.toNat) (4*u) = h/(2*u) +
      if h%(2*u) > u ∨ (h%(2*u) = u ∧ (b = true ∨ h/(2*u)%2 = 1)) then 1 else 0 := by
  have ⟨q,r⟩ := split_time h u hu b
  simp only [roundEven,q,r]
  have step : 2 * (2 * (h % (2 * u)) + b.toNat) > 4*u ∨
      (2 * (2 * (h % (2 * u)) + b.toNat) = 4*u ∧ h/(2*u)%2 = 1) ↔
      h%(2*u) > u ∨ (h%(2*u) = u ∧ (b = true ∨ h/(2*u)%2 = 1)) := by
    cases b <;> simp <;> omega
  simp only [step]
  split <;> simp

/-- The independent time conversion used by the wait algorithms
implements the same 𝔽 on the complete nonnegative real domain. -/
theorem fromTime_toNumber (t : Time) : (fromTime t).toNumber = t.toNumber := by
  have c : (fromTime t).classifier = ((2*t.halves+t.fraction.nonzero.toNat : Nat) : Int) := by
    simp only [Real.classifier,fromTime]
    by_cases b : t.fraction.nonzero = true
    · simp [b]
    · simp [Bool.eq_false_iff.mpr b]
  have e : (2*t.halves+t.fraction.nonzero.toNat)/4 = t.halves/2 := by
    have := t.fraction.nonzero.toNat_le; omega
  simp only [Real.toNumber,c,Int.natAbs_natCast,show ∀ n : Nat, decide ((n:Int) < 0) = false by simp,
    Number.roundTicks,e,time_even _ (2^((t.halves/2).log2-52)) (Nat.pow_pos (by decide)),Time.toNumber]

theorem fromTime_atLeast (t : Time) (x : Number) :
    t.atLeast x ↔ ∃ y, extended (.number x) = some y ∧ y ≤ .finite (fromTime t) := by
  cases x with
  | nan => simp [Time.atLeast,extended]
  | inf s =>
    cases s <;> simp [Time.atLeast,extended]
    · rintro (lt|e) <;> contradiction
    exact .inl rfl
  | finite s m =>
    simp only [extended,Option.some.injEq,exists_eq_left']
    have lift (r : Real) : ExtendedReal.finite r ≤ .finite (fromTime t) ↔ r ≤ fromTime t := by
      change (r < fromTime t ∨ ExtendedReal.finite r = .finite (fromTime t)) ↔
        r < fromTime t ∨ r = fromTime t
      simp
    rw [lift]
    cases s <;> simp [Time.atLeast,Real.ofTicks,Real.boundary_le,fromTime,signed] <;> omega

end Ecma262.ValueDomain
