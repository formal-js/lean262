import Ecma262.ValueDomain.Pi
import Ecma262.Runtime.MathMethods

namespace Checks.Pi
open Ecma262 Ecma262.ValueDomain Ecma262.Runtime
open Real.Circle
open scoped Real.Algebra

example (c : Plane) {r : Real} (pr : 0 < r) :
    ∃ l, Circumference c r l ∧
      (Real.divide l (2*r) (Real.ne_of_pos (diameter_pos pr))).toNumber = Math.constant .pi := by
  have h := circumference c pr
  exact ⟨_,h,by rw [ratio pr h,Real.pi_constant]⟩

example (c : Plane) {r : Real} (pr : 0 < r) (s : Real)
    (h : (full c r).Path (full c r).first (full c r).last s) :
    s ≤ Real.pi*(2*r) := (circumference c pr).1 s h

example : Real.pi.toNumber = .finite false 0x400921fb54442d18 := Real.pi_constant.symm

example : Math.constantProperty .pi =
    ⟨.data (.number Real.pi.toNumber) false,false,false⟩ := Real.pi_property

example : mathConstants[5]? = some (lit "PI",Real.pi.toNumber) := by
  rw [← Real.pi_constant]
  rfl

end Checks.Pi
