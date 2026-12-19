import Ecma262.ValueDomain.PowerAudit.Clamp
import Ecma262.ValueDomain.PowerAudit.Special

namespace Checks.PowerAudit
open Ecma262 Ecma262.ValueDomain Ecma262.Runtime
set_option exponentiation.threshold 2200

example (x y : Number) :
    x.exponentiate y = PowerAudit.steps x y := PowerAudit.all_cases x y

example (y : Number) (p : PowerAudit.Odd y) (n : ¬ PowerAudit.Positive y)
    (nonzero : y ≠ .zero ∧ y ≠ .negZero) :
    PowerAudit.steps .negZero y = .exact (.inf true) ∧
    PowerAudit.steps (.inf true) y = .exact .negZero := by
  have nn : y ≠ .nan := by
    rintro rfl
    obtain ⟨_,h,_⟩ := p
    contradiction
  have ne : ¬(y = .zero ∨ y = .negZero) := fun h => h.elim nonzero.1 nonzero.2
  change ¬(y = .zero ∨ y = .finite true 0) at ne
  simp only [PowerAudit.steps,nn,ne,n,p,ite_false,ite_true,Number.negZero]
  exact ⟨rfl,True.intro⟩

example (x : Number) (s : Bool) :
    PowerAudit.steps x (.finite s 0) = .exact .one := by
  rw [← PowerAudit.all_cases];exact (Number.Power.exponent_priority x s).2

example (b s : Bool) : PowerAudit.steps (.finite b 0x3ff0000000000000) (.inf s) =
    .exact .nan := by
  rw [← PowerAudit.all_cases]
  cases b <;> cases s <;> decide +kernel

example (b : Bool) : PowerAudit.steps (.finite b 0x3ff0000000000001) (.inf false) =
    .exact (.inf false) := by
  rw [← PowerAudit.all_cases]
  cases b <;> decide +kernel

example (b : Bool) : PowerAudit.steps (.finite b 0x3fefffffffffffff) (.inf false) =
    .exact .zero := by
  rw [← PowerAudit.all_cases]
  cases b <;> decide +kernel

example (r : Realm) :
    mathMethod r .pow [.number .negZero,.number (Number.ofInt (-3))] =
      .done (.number (.inf true)) ∧
    binaryResult r (.number .negZero) .pow (.number (Number.ofInt (-3))) =
      .done (.number (.inf true)) :=
  (Power.runtime_exact (x := .negZero) (y := Number.ofInt (-3)) (n := .inf true)
    (by decide +kernel) r []).symm

example (r : Realm) (x y : Number) :
    binaryResult r (.number x) .pow (.number y) = mathMethod r .pow [.number x,.number y] := by
  obtain ⟨a,b⟩ := PowerAudit.same r x y []
  exact a.trans b.symm

example : Word.Leading 0 32 := Word.leading (n := 0) (by decide)

example : Word.Leading 0x80000000 0 := Word.leading (n := 0x80000000) (by decide)

example : Word.Leading 1 31 := Word.leading (n := 1) (by decide)

example : Word.product 0xffffffff 5 = -5 := by decide

example : Word.imulTarget (Real.ofInt (2147483648:Nat)) (Real.ofInt (3:Nat)) =
    Real.ofInt (-2147483648) := by
  rw [Word.product_target]
  rfl

example (i : Extended) (w : Nat) (p : 0 < w) :
    Word.InRange (toFixedSizeInteger i true w p) true w := Word.fixed_range i true w p

example (i : Extended) (s : Bool) :
    mathematical (.number (Number.ofInt (toFixedSizeInteger i s 32 (by decide)))) =
      some (Word.fixed i s 32) := (Word.fixed_number i s 32 (by decide) (by decide)).2.1

example (n : Number) (x : Real) (v : mathematical (.number n) = some x) :
    Real.ofInt n.toUint32 = Real.modulo (Real.ofInt x.truncate)
      (Real.ofInt (2^32)) (Real.ofInt_nonzero (by decide)) := Word.uint_real n v

example : ClampedByte.result (.finite false 0x3fe0000000000000) = .zero := by
  rw [ClampedByte.result_index]
  decide +kernel

example : ClampedByte.result (.finite false 0x3ff8000000000000) = Number.ofInt 2 ∧
    ClampedByte.result (.finite false 0x4004000000000000) = Number.ofInt 2 := by
  rw [ClampedByte.result_index,ClampedByte.result_index]
  decide +kernel

example : ClampedByte.result (.inf false) = Number.ofInt 255 ∧
    ClampedByte.result (.inf true) = .zero ∧ ClampedByte.result .nan = .zero := by
  rw [ClampedByte.nan,ClampedByte.result_index,ClampedByte.result_index]
  decide +kernel

end Checks.PowerAudit
