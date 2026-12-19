import Ecma262.NumberRendering

namespace Checks.NumberRendering
open Ecma262 Ecma262.Number

set_option exponentiation.threshold 2200
set_option maxRecDepth 8192

def binary : Radix := ⟨2,by decide⟩
def high : Radix := ⟨36,by decide⟩
def largest : Magnitude := ⟨2047*2^52-1,by decide⟩

theorem any_radix (x : Number) (b : Radix) :
    ∃ s, Number.ToString x b s ∧ s.val.length ≤ 1132 := by
  obtain ⟨s,h⟩ := Number.ToString.total x b
  exact ⟨s,h,h.length_le⟩

theorem any_decimal (x : Number) :
    ∃ s, Number.ToString x decimal s ∧ s.val.length ≤ 25 := by
  obtain ⟨s,h⟩ := Number.ToString.total x decimal
  exact ⟨s,h,h.decimal_length_le⟩

example : ∃ s, Number.ToString (.finite true largest) high s ∧ s.val.length ≤ 1132 :=
  any_radix _ _

example : ∃ w : Numeral, w.Shortest decimal largest ∧ w.k ≤ 17 ∧ ¬ decimal.val ∣ w.s := by
  obtain ⟨w,h⟩ := Numeral.shortest_exists decimal largest (by decide)
  exact ⟨w,h,h.decimal_bound (by decide),h.not_divisible⟩

example (b : Radix) : Number.ToString Number.negZero b ⟨[48],by decide⟩ := by
  simp [Number.ToString,Number.negZero]

theorem single_digit {b : Radix} {m : Magnitude} {n : Int} {s : Nat}
    (ok : (Numeral.mk n 1 s).represents b m) : (Numeral.mk n 1 s).Shortest b m :=
  ⟨ok,fun _ h => h.1⟩

theorem least_binary : (Numeral.mk (-1073) 1 1).Shortest binary 1 := by
  apply single_digit
  refine ⟨by decide,by decide,by decide,?_⟩
  change roundTicks false (1*scale) (1*scale) _ = _
  rw [roundTicks_scaled false 1 1 scale (by decide) (by decide)]
  rfl

example : Number.ToString (.finite true 1) binary
    ⟨[45,48,46] ++ List.replicate 1073 48 ++ [49],by simp⟩ := by
  have eq := least_binary.realizes (by decide) true
  refine Eq.mp (congrArg (Number.ToString _ _) (Subtype.ext ?_)) eq
  simp only [Numeral.Shortest.output,Numeral.format]
  norm_cast
  simp [binary,digits,digit]

/-- Both 4e-324 and 5e-324 are permitted shortest spellings. -/
theorem least_decimal_four : (Numeral.mk (-323) 1 4).Shortest decimal 1 := by
  apply single_digit
  refine ⟨by decide,by decide,by decide,?_⟩
  decide

theorem least_decimal_five : (Numeral.mk (-323) 1 5).Shortest decimal 1 := by
  apply single_digit
  refine ⟨by decide,by decide,by decide,?_⟩
  decide

example : Number.ToString (.finite false 1) decimal ⟨[52,101,45,51,50,52],by decide⟩ := by
  have eq := least_decimal_four.realizes (by decide) false
  refine Eq.mp (congrArg (Number.ToString _ _) (Subtype.ext ?_)) eq
  simp only [Numeral.Shortest.output,Numeral.format]
  norm_cast
  simp [decimal,digits,digit]

example : Number.ToString (.finite false 1) decimal ⟨[53,101,45,51,50,52],by decide⟩ := by
  have eq := least_decimal_five.realizes (by decide) false
  refine Eq.mp (congrArg (Number.ToString _ _) (Subtype.ext ?_)) eq
  simp only [Numeral.Shortest.output,Numeral.format]
  norm_cast
  simp [decimal,digits,digit]

end Checks.NumberRendering
