module

public import Ecma262.ValueDomain.CompareAudit.Effects

@[expose] public section

/-!
IsLessThan and IsLooselyEqual (draft lines 5776–5869).

* `run_less`, `run_loose` specify the heap effects and results for arbitrary
  operands, including objects. `less_normal`, `less_error`, `less_undefined`
  and `loose_error` isolate individual completion cases.
* The theorems below specialize these operations to direct primitive
  computations. The String clauses use generated syntax derivations.
-/

namespace Ecma262.ValueDomain.CompareAudit
open Grammar Grammar.StringNumeric

theorem numeric_order (cfg : RealmOptions) (x y : Numeric) (leftFirst : Bool) (result : Option Bool) :
    isLessThan cfg (value x) (value y) leftFirst = .done result ↔ Order x y result := by
  rw [order_iff]
  cases x <;> cases y <;> cases leftFirst <;>
    exact ⟨fun e => Eval.done.inj e,fun e => congrArg Eval.done e⟩

/-- False is stronger than failure of the strict order. It witnesses
either equality or the opposite strict inequality, ruling out NaN. -/
theorem order_false_iff (x y : Numeric) :
    Order x y (some false) ↔ Equal x y ∨ Order y x (some true) := by
  cases hx : extended x <;> cases hy : extended y <;> simp [Order,Equal,hx,hy]
  rename_i a b
  constructor
  · intro h
    rcases ExtendedReal.trichotomy a b with l|e|r
    · contradiction
    · exact Or.inl e.symm
    · exact Or.inr r
  rintro (rfl|r) l
  · exact ExtendedReal.lt_irrefl _ l
  · exact ExtendedReal.lt_irrefl _ (ExtendedReal.lt_trans l r)

theorem numeric_false (cfg : RealmOptions) (x y : Numeric) (leftFirst : Bool) :
    isLessThan cfg (value x) (value y) leftFirst = .done (some false) ↔
      isLooselyEqual cfg (value x) (value y) = .done true ∨
      isLessThan cfg (value y) (value x) (!leftFirst) = .done (some true) := by
  rw [numeric_order,numeric_order,order_false_iff,numeric_loose_iff]
  rfl

theorem big_string (cfg : RealmOptions) (z : Int) (s : JSString)
    (leftFirst : Bool) (result : Option Bool) :
    isLessThan cfg (.bigint z) (.string s) leftFirst = .done result ↔
      BigString s (z < ·) result := by
  rw [bigString_iff _ _ (BigInt.lessThan z) (fun _ => decide_eq_true_iff)]
  cases leftFirst <;> exact ⟨fun e => Eval.done.inj e,fun e => congrArg Eval.done e⟩

theorem string_big (cfg : RealmOptions) (s : JSString) (z : Int)
    (leftFirst : Bool) (result : Option Bool) :
    isLessThan cfg (.string s) (.bigint z) leftFirst = .done result ↔
      BigString s (· < z) result := by
  rw [bigString_iff _ _ (BigInt.lessThan · z) (fun _ => decide_eq_true_iff)]
  cases leftFirst <;> exact ⟨fun e => Eval.done.inj e,fun e => congrArg Eval.done e⟩

theorem big_string_equal (cfg : RealmOptions) (z : Int) (s : JSString) (b : Bool) :
    isLooselyEqual cfg (.bigint z) (.string s) = .done b ↔
      (b = true ↔ StringToBigInt s (some z)) := by
  change Eval.done (NumericText.stringToBigInt s == some z) = .done b ↔ _
  rw [Eval.done.injEq,eq_comm,Bool.eq_iff_iff,bigint_iff,beq_iff_eq]

theorem string_big_equal (cfg : RealmOptions) (s : JSString) (z : Int) (b : Bool) :
    isLooselyEqual cfg (.string s) (.bigint z) = .done b ↔
      (b = true ↔ StringToBigInt s (some z)) :=
  big_string_equal cfg z s b

theorem number_string (cfg : RealmOptions) (n : Number) (s : JSString)
    (leftFirst : Bool) (result : Option Bool) :
    isLessThan cfg (.number n) (.string s) leftFirst = .done result ↔
      ∃ m, StringToNumber cfg.roundUp s m ∧ Order (.number n) (.number m) result := by
  simp only [number_iff,exists_eq_left',← numeric_order cfg _ _ leftFirst]
  cases leftFirst <;> rfl

theorem string_number (cfg : RealmOptions) (s : JSString) (n : Number)
    (leftFirst : Bool) (result : Option Bool) :
    isLessThan cfg (.string s) (.number n) leftFirst = .done result ↔
      ∃ m, StringToNumber cfg.roundUp s m ∧ Order (.number m) (.number n) result := by
  simp only [number_iff,exists_eq_left',← numeric_order cfg _ _ leftFirst]
  cases leftFirst <;> rfl

theorem number_string_equal (cfg : RealmOptions) (n : Number) (s : JSString) (b : Bool) :
    isLooselyEqual cfg (.number n) (.string s) = .done b ↔
      (b = true ↔ ∃ m, StringToNumber cfg.roundUp s m ∧ Equal (.number n) (.number m)) := by
  simp only [number_iff,exists_eq_left',equal_iff cfg]
  rfl

theorem string_number_equal (cfg : RealmOptions) (s : JSString) (n : Number) (b : Bool) :
    isLooselyEqual cfg (.string s) (.number n) = .done b ↔
      (b = true ↔ ∃ m, StringToNumber cfg.roundUp s m ∧ Equal (.number n) (.number m)) :=
  number_string_equal cfg n s b

end Ecma262.ValueDomain.CompareAudit
