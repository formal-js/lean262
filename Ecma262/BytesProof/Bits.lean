module

public import Ecma262.BytesProof.Widen

@[expose] public section

namespace Ecma262.Buffer.Format
open Number

/-- Combine a sign and the concatenation of the exponent and fraction. -/
def join (f : Format) (negative : Bool) (rank : Nat) :=
  (if negative then f.signBit else 0) + rank

theorem join_bound (f : Format) (neg : Bool) (ok : r < f.signBit) :
    f.join neg r < 2*f.signBit := by
  cases neg <;> simp [join] <;> omega

theorem join_split (f : Format) (neg : Bool) (ok : r < f.signBit) :
    decide (f.join neg r ≥ f.signBit) = neg ∧ f.join neg r % f.signBit = r := by
  cases neg <;> simp [join,Nat.mod_eq_of_lt ok,Nat.add_mod_left,ok]

theorem split_join (f : Format) {bits : Nat} (ok : bits < 2*f.signBit) :
    f.join (decide (bits ≥ f.signBit)) (bits % f.signBit) = bits := by
  by_cases high : bits ≥ f.signBit
  · have rem : bits % f.signBit = bits - f.signBit := by
      rw [Nat.mod_eq_sub_mod high,Nat.mod_eq_of_lt (by omega)]
    simp only [join,decide_eq_true high,ite_true,rem]
    omega
  · simp [join,high,Nat.mod_eq_of_lt (by omega : bits < f.signBit)]

theorem fields (f : Format) (ok : r < f.signBit) :
    (r/f.block = f.maxExponent ↔ f.infinity ≤ r) ∧
    (f.infinity ≤ r → (r%f.block = 0 ↔ r = f.infinity)) := by
  cases f <;> simp only [block,fractionBits,signBit,maxExponent,infinity] at * <;> omega

theorem decode_join (f : Format) (neg : Bool) (ok : r < f.signBit) :
    f.decode (f.join neg r) =
      if f.infinity ≤ r then (if r = f.infinity then .inf neg else .nan)
      else roundTicks neg (f.grid r) 1 (by decide) := by
  obtain ⟨signEq,rankEq⟩ := f.join_split neg ok
  unfold decode
  simp only [signEq,rankEq]
  obtain ⟨exp,frac⟩ := f.fields ok
  change (if r/f.block = f.maxExponent then
    (if r%f.block = 0 then .inf neg else .nan) else roundTicks neg (f.grid r) 1 (by decide)) = _
  simp only [exp]
  split
  next ge => simp only [frac ge]
  · rfl

theorem decode_infinity (f : Format) (neg : Bool) :
    f.decode (f.join neg f.infinity) = .inf neg := by
  rw [f.decode_join neg f.infinity_lt,ite_eq_left (Nat.le_refl _),ite_eq_left rfl]

theorem decode_finite (f : Format) (neg : Bool) (ok : r < f.infinity) :
    ∃ m : Magnitude, ticks m = f.grid r ∧ f.decode (f.join neg r) = .finite neg m := by
  rw [f.decode_join neg (Nat.lt_trans ok f.infinity_lt),ite_eq_right (Nat.not_le_of_gt ok)]
  exact f.exact_widen ok neg

theorem decode_nan (f : Format) {bits : Nat} (valid : bits < 2*f.signBit) :
    f.decode bits = .nan ↔ f.infinity < bits % f.signBit := by
  let neg := decide (bits ≥ f.signBit)
  let r := bits % f.signBit
  have ok : r < f.signBit := Nat.mod_lt _ f.signBit_pos
  have eq : f.decode bits = f.decode (f.join neg r) := congrArg f.decode (f.split_join valid).symm
  rw [eq]
  by_cases finite : r < f.infinity
  · obtain ⟨m,_,value⟩ := f.decode_finite neg finite
    rw [value]
    exact iff_of_false (by simp) (Nat.not_lt_of_ge (Nat.le_of_lt finite))
  rw [f.decode_join neg ok,ite_eq_left (Nat.le_of_not_gt finite)]
  change (if r = f.infinity then Number.inf neg else .nan) = .nan ↔ f.infinity < r
  split <;> simp <;> omega

theorem encode_bound (f : Format) (nan : NaNChoice) (id : Nat) (x : Number) :
    f.encode nan id x < 2*f.signBit := by
  cases x with
  | nan => exact (nan f id).property.1
  | inf neg => exact f.join_bound neg f.infinity_lt
  | finite neg m =>
    exact f.join_bound neg (Nat.lt_of_le_of_lt (f.rounded_best (ticks m)).1 f.infinity_lt)

theorem decode_encode (f : Format) (nan : NaNChoice) (id : Nat) (x : Number) :
    f.decode (f.encode nan id x) = f.narrow x := by
  cases x with
  | nan => exact (f.decode_nan (nan f id).property.1).mpr (nan f id).property.2
  | inf neg => exact f.decode_infinity neg
  | finite => rfl

theorem encode_join (f : Format) (nan : NaNChoice) (id : Nat) (neg : Bool)
    (ok : r ≤ f.infinity) : f.encode nan id (f.decode (f.join neg r)) = f.join neg r := by
  rcases Nat.eq_or_lt_of_le ok with rfl | finite
  · rw [decode_infinity]
    rfl
  · obtain ⟨m,eq,value⟩ := f.decode_finite neg finite
    rw [value]
    change f.join neg (f.rounded (ticks m)) = _
    rw [eq,f.rounded_grid (Nat.le_of_lt finite)]

/-- Bitwise round trip in the input direction, with the only permitted
change being the implementation's choice of NaN encoding. -/
theorem encode_decode (f : Format) (nan : NaNChoice) (id : Nat) {bits : Nat} (valid : bits < 2*f.signBit) :
    f.encode nan id (f.decode bits) =
      if f.infinity < bits % f.signBit then (nan f id).val else bits := by
  split
  next isNan =>
    rw [(f.decode_nan valid).mpr isNan]
    rfl
  next notNan =>
    have h := f.encode_join nan id (decide (bits ≥ f.signBit)) (Nat.le_of_not_gt notNan)
    rwa [f.split_join valid] at h

theorem narrow_decode (f : Format) {bits : Nat} (valid : bits < 2*f.signBit) :
    f.narrow (f.decode bits) = f.decode bits := by
  by_cases isNan : f.infinity < bits % f.signBit
  · rw [(f.decode_nan valid).mpr isNan]; rfl
  let nan : NaNChoice := fun g _ => ⟨g.infinity+1,by cases g <;> decide⟩
  rw [← f.decode_encode nan 0,f.encode_decode nan 0 valid,ite_eq_right isNan]

theorem narrow_idempotent (f : Format) (x : Number) : f.narrow (f.narrow x) = f.narrow x := by
  let nan : NaNChoice := fun g _ => ⟨g.infinity+1,by cases g <;> decide⟩
  rw [← f.decode_encode nan 0 x]
  exact f.narrow_decode (f.encode_bound nan 0 x)

end Ecma262.Buffer.Format
