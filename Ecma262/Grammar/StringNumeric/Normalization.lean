module

public import Ecma262.Grammar.StringNumeric.Decimal

@[expose] public section

namespace Ecma262.Grammar.DecimalMV

theorem value_skip (xs : List Nat) : value (skipZero xs) = value xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : x = 48
    · subst x
      change value (skipZero xs) = _
      exact ih
    simp [skipZero,eq]

theorem value_zeros (xs : List Nat) (h : ∀ x ∈ xs, x = 48) : value xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h₀ := h x (by simp)
    have h₁ := ih (fun y hy => h y (by simp [hy]))
    subst x
    exact h₁

theorem trailing_zeros (xs : List Nat) :
    ∃ tail, xs = stripEnd xs ++ tail ∧ ∀ x ∈ tail, x = 48 := by
  let tail := (xs.reverse.takeWhile (· == 48)).reverse
  refine ⟨tail,?_,?_⟩
  · have h := congrArg List.reverse (List.takeWhile_append_dropWhile (p := (· == 48)) (l := xs.reverse))
    rw [List.reverse_append,List.reverse_reverse] at h
    exact h.symm
  · intro x hx
    have member := List.mem_reverse.mp hx
    have h (ds : List Nat) (m : x ∈ ds.takeWhile (· == 48)) : x = 48 := by
      induction ds with
      | nil => contradiction
      | cons d ds ih =>
        by_cases eq : d = 48
        · simp [eq] at m
          exact m.elim id ih
        · simp [eq] at m
    exact h _ member

theorem trim_value (xs : List Nat) :
    value xs = value (stripEnd xs) * 10^(xs.length - (stripEnd xs).length) := by
  obtain ⟨tail,eq,allZero⟩ := trailing_zeros xs
  have h := congrArg value eq
  have len := congrArg List.length eq
  rw [List.length_append] at len
  rw [append,value_zeros tail allZero,Nat.add_zero] at h
  rw [show xs.length - (stripEnd xs).length = tail.length by omega]
  exact h

theorem shift_power (c k : Nat) (e : Int) :
    toNumber (c * 10^k) e = toNumber c (e+k) := by
  let a := c * 10^k * 10^e.toNat
  let b := c * 10^(e+k).toNat
  let d := 10^(-e).toNat
  let f := 10^(-(e+k)).toNat
  have eq : a * f = b * d := by
    unfold a b d f
    rw [Nat.mul_assoc c,Nat.mul_assoc c,Nat.mul_assoc c,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
    congr 2
    omega
  have equality : (a : Int) * (f : Int) = (b : Int) * (d : Int) := by
    rw [← Int.natCast_mul,← Int.natCast_mul,eq]
  have proof := Number.rational_independent a b d f (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) equality
  rw [Int.natAbs_natCast,Int.natAbs_natCast,decide_eq_false (show ¬ (a : Int) < 0 by omega),
    decide_eq_false (show ¬ (b : Int) < 0 by omega)] at proof
  exact proof

theorem zero_any_exponent (e : Int) : toNumber 0 e = .zero := by
  apply (Number.roundTicks_zero_iff _ _ _ _).mpr
  simp

/-- If the significant part has at most twenty digits, including zero,
RoundMVResult equals direct nearest-even rounding of the original value.
Leading and trailing zeroes affect neither the precision nor the policy. -/
theorem round_short (up : NumericText.Choice) (mv : DecimalMV) (valid : Valid mv.digits)
    (small : (stripEnd (skipZero mv.digits)).length ≤ 20) :
    round up mv = toNumber (value mv.digits) mv.exponent := by
  rw [round_eq up mv valid,← value_skip mv.digits]
  unfold chosen
  let xs := skipZero mv.digits
  let sig := stripEnd xs
  have le : sig.length ≤ 20 := small
  have bounds : sig.length ≤ xs.length := by
    obtain ⟨tail,h,_⟩ := trailing_zeros xs
    have length := congrArg List.length h
    rw [List.length_append] at length
    unfold sig
    omega
  by_cases h : xs = []
  · simp [show skipZero mv.digits = [] from h,show value [] = 0 from rfl,zero_any_exponent]
  have shift : ((xs.length : Int) - sig.length) = (↑(xs.length - sig.length) : Int) := by omega
  have hs : skipZero mv.digits ≠ [] := h
  simp only [List.isEmpty_iff,hs,ite_false]
  have trim := trim_value xs
  rw [show value (skipZero mv.digits) = value sig * 10^(xs.length - sig.length) from trim,shift_power]
  have htake : sig.take 20 = sig := List.take_of_length_le le
  have hn : sig.length - 20 = 0 := by omega
  simp [htake,hn,show skipZero mv.digits = xs from rfl,show stripEnd xs = sig from rfl,shift]

end Ecma262.Grammar.DecimalMV
