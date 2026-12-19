module

public import Ecma262.BytesProof.Raw

@[expose] public section

namespace Ecma262.Buffer.Format
open Number
set_option exponentiation.threshold 2200

theorem midpoint (f : Format) {n i : Nat} (fits : i < f.infinity)
    (tie : f.grid i + f.grid (i+1) = 2*n) :
    f.rounded n = if f.coefficient i % 2 = 0 then i else i+1 := by
  have spread : f.grid i < f.grid (i+1) := f.grid_strict (Nat.lt_succ_self i)
  apply (f.rounded_best n).unique
  apply f.best_adjacent fits (by omega) (by omega)
  rw [f.parity]
  split
  · left; exact ⟨rfl,by unfold Rounding.preferred distance; omega⟩
  · right; exact ⟨rfl,by unfold Rounding.preferred distance; omega⟩

theorem rounded_zero_iff (f : Format) (n : Nat) :
    f.rounded n = 0 ↔ 2*n ≤ 2^f.shift := by
  have best := f.rounded_best n
  have first : f.grid 1 = 2^f.shift := by cases f <;> decide
  constructor
  · intro zero
    rw [zero] at best
    have better := best.2 1 f.infinity_pos (by decide)
    unfold distance at better
    rw [grid_zero,first] at better
    have pos : 0 < 2^f.shift := Nat.pow_pos (by decide)
    omega
  · intro tiny
    apply best.unique
    apply f.best_adjacent (r:=0) f.infinity_pos (by rw [grid_zero]; omega)
      (by rw [first]; have pos : 0 < 2^f.shift := Nat.pow_pos (by decide); omega)
    left
    refine ⟨rfl,?_⟩
    unfold Rounding.preferred distance
    rw [grid_zero,first]
    omega

theorem rounded_infinity_iff (f : Format) (n : Nat) :
    f.rounded n = f.infinity ↔ f.grid (f.infinity-1) + f.grid f.infinity ≤ 2*n := by
  have best := f.rounded_best n
  have top := f.infinity_pos
  have prev := f.grid_strict (show f.infinity-1 < f.infinity by omega)
  constructor
  · intro overflow
    rw [overflow] at best
    have better := best.2 (f.infinity-1) (by omega) (by omega)
    unfold distance at better
    omega
  · intro large
    apply best.unique
    by_cases beyondTop : f.grid f.infinity ≤ n
    · exact f.beyond beyondTop
    have eq : f.infinity-1+1 = f.infinity := by omega
    apply f.best_adjacent (r:=f.infinity-1) (by omega) (by omega) (by rw [eq]; omega)
    right
    refine ⟨eq.symm,?_⟩
    unfold Rounding.preferred distance
    rw [eq]
    have even : f.infinity % 2 = 0 := by cases f <;> decide
    omega

theorem narrow_zero_iff (f : Format) (neg : Bool) (m : Magnitude) :
    f.narrow (.finite neg m) = .finite neg 0 ↔ 2*ticks m ≤ 2^f.shift := by
  rw [← f.conversion_iff,← f.rounded_zero_iff]
  have zero : ticks 0 = f.grid 0 := (f.grid_zero).symm
  constructor
  · rintro ⟨r,best,⟨_,impossible⟩ | ⟨_,target,eq,value⟩⟩
    · contradiction
    · rw [(f.rounded_best _).unique best]
      have coord := congrArg ticks (Number.finite.inj value).2
      by_cases same : r = 0
      · exact same
      have strict := f.grid_strict (Nat.pos_of_ne_zero same)
      omega
  · intro chose
    have best := f.rounded_best (ticks m)
    rw [chose] at best
    exact ⟨0,best,.inr ⟨f.infinity_pos,0,zero,rfl⟩⟩

theorem narrow_infinity_iff (f : Format) (neg : Bool) (m : Magnitude) :
    f.narrow (.finite neg m) = .inf neg ↔
      f.grid (f.infinity-1) + f.grid f.infinity ≤ 2*ticks m := by
  rw [← f.conversion_iff,← f.rounded_infinity_iff]
  constructor
  · rintro ⟨r,best,⟨rfl,_⟩ | ⟨_,_,_,impossible⟩⟩
    · exact (f.rounded_best _).unique best
    · contradiction
  · intro chose
    exact ⟨_,f.rounded_best _,.inl ⟨chose,rfl⟩⟩

end Ecma262.Buffer.Format
