import Ecma262.ValueDomain.CompareAudit

namespace Checks.CompareAudit
open Ecma262 Ecma262.ValueDomain Ecma262.ValueDomain.CompareAudit Ecma262.Runtime
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192

variable (cfg : RealmOptions) (first : Bool)

example (s : Bool) :
    isLooselyEqual cfg (.number (.finite s 0)) (.bigint 0) = .done true :=
  (equal_iff cfg (.number (.finite s 0)) (.bigint 0) true).mp (iff_of_true rfl (equal_signed_zero s))

example (s : Bool) (z : Int) :
    isLessThan cfg (.number (.finite s 0)) (.bigint z) first = .done (some (decide (0 < z))) :=
  (numeric_order cfg (.number (.finite s 0)) (.bigint z) first _).mpr
    ((order_signed_zero s z _).mpr decide_eq_true_iff)

example (z : Int) :
    isLessThan cfg (.number .nan) (.bigint z) first = .done none ∧
    isLessThan cfg (.bigint z) .undefined first = .done none ∧
    isLooselyEqual cfg (.bigint z) (.number .nan) = .done false := by
  cases first <;> exact ⟨rfl,rfl,rfl⟩

example (s : Bool) (z : Int) :
    isLessThan cfg (.number (.inf s)) (.bigint z) first = .done (some s) ∧
    isLessThan cfg (.bigint z) (.number (.inf s)) first = .done (some (!s)) ∧
    isLooselyEqual cfg (.number (.inf s)) (.bigint z) = .done false := by
  cases first <;> exact ⟨rfl,rfl,rfl⟩

example : isLooselyEqual cfg .null .undefined = .done true ∧
    isLooselyEqual cfg .null (.bigint 0) = .done false ∧
    isLessThan cfg .null (.bigint 1) first = .done (some true) := by
  cases first <;> exact ⟨rfl,rfl,rfl⟩

/-- U+10000 starts with a UTF-16 code unit smaller than U+E000. -/
example : isLessThan cfg (.string ⟨[0xd800,0xdc00],by decide⟩)
    (.string ⟨[0xe000],by decide⟩) first = .done (some true) := by
  cases first <;> rfl

/-- Exponents are valid in StringNumericLiteral but not StringIntegerLiteral. -/
example :
    isLessThan cfg (.bigint 999) (.string (lit "1e3")) first = .done none ∧
    isLessThan cfg (.string (lit "1e3")) (.bigint 1001) first = .done none ∧
    isLooselyEqual cfg (.string (lit "1e3")) (.bigint 1000) = .done false ∧
    isLooselyEqual cfg (.string (lit "1e3")) (.number (.ofInt 1000)) = .done true := by
  have same : NumericText.stringToNumber cfg.roundUp (lit "1e3") =
      NumericText.roundMVResult cfg.roundUp [49] 3 := by rfl
  have eq : Number.equal (.ofInt 1000)
      (NumericText.stringToNumber cfg.roundUp (lit "1e3")) = true := by
    rw [same]
    unfold NumericText.roundMVResult
    dsimp only
    generalize cfg.roundUp _ _ = b
    cases b <;> decide +kernel
  cases first <;> exact ⟨rfl,rfl,rfl,congrArg Eval.done eq⟩

/-- Rounding the integer to binary64 would discard the distinguishing bit.
String–BigInt preserves it, while String–Number rounds to a Number. -/
example :
    let z := 9007199254740993
    isLessThan cfg (.number (.ofInt z)) (.bigint z) first = .done (some true) ∧
    isLooselyEqual cfg (.number (.ofInt z)) (.bigint z) = .done false ∧
    isLooselyEqual cfg (.bigint z) (.string (lit "9007199254740993")) = .done true ∧
    isLooselyEqual cfg (.number (.ofInt (z-1))) (.string (lit "9007199254740993")) = .done true := by
  have same : NumericText.stringToNumber cfg.roundUp (lit "9007199254740993") =
      NumericText.roundMVResult cfg.roundUp [57, 48, 48, 55, 49, 57, 57, 50, 53, 52, 55, 52, 48, 57, 57, 51] 0 := by rfl
  have eq : Number.equal (.ofInt 9007199254740992)
      (NumericText.stringToNumber cfg.roundUp (lit "9007199254740993")) = true := by
    rw [same]
    unfold NumericText.roundMVResult
    dsimp only
    generalize cfg.roundUp _ _ = b
    cases b <;> decide +kernel
  cases first <;> exact ⟨rfl,rfl,rfl,congrArg Eval.done eq⟩

example :
    isLessThan cfg (.number (.finite false 0x7fefffffffffffff)) (.bigint (2^1024)) first =
      .done (some true) := by
  cases first <;> rfl

end Checks.CompareAudit
