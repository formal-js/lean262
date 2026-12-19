module

public import Ecma262.ValueDomain.Numeric
public import Ecma262.Grammar.StringNumeric.Equivalence
public import Ecma262.Grammar.StringNumeric.NumberEquivalence

@[expose] public section

namespace Ecma262.ValueDomain.CompareAudit
open Grammar Grammar.StringNumeric

/-- The third normal comparison result denotes ECMAScript undefined.
A Boolean result compares the actual extended mathematical values. This
also covers comparisons of finite Numbers against unbounded BigInts. -/
def Order (x y : Numeric) : Option Bool → Prop
  | none => x = .number .nan ∨ y = .number .nan
  | some b => ∃ a c, extended x = some a ∧ extended y = some c ∧ (b = true ↔ a < c)

theorem order_iff (x y : Numeric) (result : Option Bool) :
    Order x y result ↔ numericLess x y = result := by
  cases result with
  | none => simp only [Order,numericLess_none,extended_domain]
  | some b =>
    have un := numericLess_none x y
    have lt := numericLess_iff x y
    rw [Order]
    cases hx : extended x <;> cases hy : extended y <;>
      simp [hx,hy] at un lt ⊢
    all_goals cases e : numericLess x y <;> simp [e] at un lt ⊢
    rw [← lt]
    exact Bool.eq_iff_iff.symm.trans eq_comm

def Equal (x y : Numeric) : Prop :=
  ∃ r, extended x = some r ∧ extended y = some r

theorem equal_iff (cfg : RealmOptions) (x y : Numeric) (b : Bool) :
    (b = true ↔ Equal x y) ↔ isLooselyEqual cfg (value x) (value y) = .done b := by
  have desc := numeric_loose_iff cfg x y
  have pure : ∃ r, isLooselyEqual cfg (value x) (value y) = .done r := by
    cases x <;> cases y <;> exact ⟨_,rfl⟩
  obtain ⟨r,hr⟩ := pure
  rw [hr,Eval.done.injEq] at desc ⊢
  unfold Equal
  rw [← desc]
  exact Bool.eq_iff_iff.symm.trans eq_comm

theorem mixed_equal (n : Number) (i : Int) :
    Equal (.number n) (.bigint i) ↔ mathematical (.number n) = some (.ofInt i) := by
  rw [← extended_finite]
  change (∃ r, extended (.number n) = some r ∧
    some (ExtendedReal.finite (.ofInt i)) = some r) ↔ _
  simp

theorem mixed_integer (n : Number) (i : Int) :
    Equal (.number n) (.bigint i) ↔ n.isIntegral ∧ n.intForBits = i := by
  rw [mixed_equal]
  constructor
  · intro h
    have ok := (integral_iff _).mpr ⟨i,h⟩
    exact ⟨ok,Real.ofInt_inj.mp (Option.some.inj ((integral_value _ ok).symm.trans h))⟩
  rintro ⟨ok,rfl⟩
  exact integral_value _ ok

theorem equal_symm (x y : Numeric) : Equal x y ↔ Equal y x :=
  exists_congr (fun _ => and_comm)

theorem equal_signed_zero (s : Bool) :
    Equal (.number (.finite s 0)) (.bigint 0) :=
  (mixed_equal _ _).mpr (signed_zero s)

theorem order_signed_zero (s : Bool) (i : Int) (b : Bool) :
    Order (.number (.finite s 0)) (.bigint i) (some b) ↔ (b = true ↔ 0 < i) := by
  rw [order_iff]
  have cmp : 0 < i * (Number.scale:Int) ↔ 0 < i := by
    simpa using Int.mul_lt_mul_right (b := 0) (c := i) Real.scale_pos
  simp [numericLess,show Number.ticks 0 = 0 by decide,Number.signed,cmp]
  exact eq_comm.trans (Bool.eq_iff_iff.trans (iff_congr Iff.rfl decide_eq_true_iff))

/-- ToNumeric on primitive inputs. none represents a type error, which
is distinct from converting undefined or an invalid numeric string to NaN. -/
def AsNumeric (cfg : RealmOptions) : Value → Option Numeric → Prop
  | .undefined, n => n = some (.number .nan)
  | .null, n => n = some (.number .zero)
  | .boolean b, n => n = some (.number (if b then .one else .zero))
  | .string s, n => ∃ v, StringToNumber cfg.roundUp s v ∧ n = some (.number v)
  | .number x, n => n = some (.number x)
  | .bigint x, n => n = some (.bigint x)
  | .symbol _, n => n = none
  | .object _, _ => False

def conversion (cfg : RealmOptions) : Value → Option Numeric
  | .undefined => some (.number .nan)
  | .null => some (.number .zero)
  | .boolean b => some (.number (boolNumber b))
  | .string s => some (.number (NumericText.stringToNumber cfg.roundUp s))
  | .number x => some (.number x)
  | .bigint x => some (.bigint x)
  | _ => none

theorem asNumeric_iff (cfg : RealmOptions) (x : Primitive) (n : Option Numeric) :
    AsNumeric cfg x.val n ↔ n = conversion cfg x.val := by
  obtain ⟨x,h⟩ := x
  cases x <;> first | rfl | exact False.elim (h rfl) |
    simp [AsNumeric,number_iff,conversion]

theorem conversion_eval (cfg : RealmOptions) (x : Primitive) :
    numericOf cfg x = (match conversion cfg x.val with
      | none => .raise .typeError
      | some n => .done n) := by
  obtain ⟨x,h⟩ := x
  cases x <;> first | rfl | exact False.elim (h rfl)

end Ecma262.ValueDomain.CompareAudit
