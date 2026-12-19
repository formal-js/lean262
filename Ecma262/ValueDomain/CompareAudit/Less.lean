module

public import Ecma262.ValueDomain.CompareAudit.Numeric
public import Ecma262.SpecificationTypes.Lists
public import Ecma262.Runtime.OperatorsAudit.Coercion

@[expose] public section

/-!
IsLessThan (draft lines 5776–5834). The first two conversions can
mutate the heap or throw. No user code runs once both operands have
become primitives. String–String comparisons observe code units,
String–BigInt comparisons use StringIntegerLiteral, and only the
remaining comparisons use ToNumeric.
-/

namespace Ecma262.ValueDomain.CompareAudit
open Grammar Grammar.StringNumeric SpecificationTypes
open Ecma262.Runtime Ecma262.Runtime.ReferenceRecords Ecma262.Runtime.OperatorsAudit

def normal (P : α → Prop) : Effect α :=
  fun h final out => final = h ∧ ∃ v, P v ∧ out = .ok v

theorem normal_eq {P : α → Prop} (v : α) (ok : ∀ w, P w ↔ v = w) :
    normal P = success v := by
  funext h final out
  simp only [normal,ok,exists_eq_left',success]

def numericOrder (a b : Option Numeric) : Effect (Option Bool) :=
  match a,b with
  | some x,some y => normal (Order x y)
  | _,_ => failure .typeError

def convertedOrder (cfg : RealmOptions) (x y : Primitive) : Effect (Option Bool) :=
  fun h final out => ∃ a b, AsNumeric cfg x.val a ∧ AsNumeric cfg y.val b ∧
    numericOrder a b h final out

def convertCompare (cfg : RealmOptions) (x y : Primitive) : Eval (Option Bool) := do
  return numericLess (← numericOf cfg x) (← numericOf cfg y)

theorem converted_eq (δ : Dispatch) (cfg : RealmOptions) (x y : Primitive) :
    coercion δ (convertCompare cfg x y) = convertedOrder cfg x y := by
  have reduce : convertedOrder cfg x y = numericOrder (conversion cfg x.val) (conversion cfg y.val) := by
    funext h final out
    simp [convertedOrder,asNumeric_iff]
  rw [reduce,convertCompare,conversion_eval,conversion_eval]
  cases conversion cfg x.val <;> cases conversion cfg y.val
  · rfl
  · rfl
  · rfl
  rename_i a b
  exact (normal_eq _ (order_iff a b)).symm

/-- A valid integer spelling produces a Boolean, while a syntax failure
is the normal undefined result, with no abrupt completion. -/
def BigString (s : JSString) (test : Int → Prop) : Option Bool → Prop
  | none => StringToBigInt s none
  | some b => ∃ z, StringToBigInt s (some z) ∧ (b = true ↔ test z)

theorem bigString_iff (s : JSString) (test : Int → Prop) (evaluate : Int → Bool)
    (bit : ∀ z, evaluate z = true ↔ test z) (w : Option Bool) :
    BigString s test w ↔ (NumericText.stringToBigInt s).map evaluate = w := by
  cases w with
  | none => simp [BigString,bigint_iff]
  | some b =>
    simp only [BigString,bigint_iff,Option.map_eq_some_iff]
    apply exists_congr
    intro z
    rw [← bit]
    exact and_congr_right (fun _ => Bool.eq_iff_iff.symm.trans eq_comm)

theorem bigString_eq (s : JSString) (test : Int → Prop) (evaluate : Int → Bool)
    (bit : ∀ z, evaluate z = true ↔ test z) :
    normal (BigString s test) = success ((NumericText.stringToBigInt s).map evaluate) := by
  exact normal_eq _ (bigString_iff s test evaluate bit)

def textOrder (s t : JSString) : Effect (Option Bool) :=
  normal (fun result => ∃ b, result = some b ∧ (b = true ↔ Earlier s.val t.val))

theorem textOrder_eq (s t : JSString) :
    textOrder s t = success (some (decide (s.val < t.val))) := by
  apply normal_eq
  intro w
  cases w with
  | none => simp
  | some b =>
    simp only [Option.some.injEq,exists_eq_left',earlier_iff]
    exact (iff_congr Iff.rfl decide_eq_true_iff.symm).trans (Bool.eq_iff_iff.symm.trans eq_comm)

def primitiveOrder (cfg : RealmOptions) (x y : Primitive) : Effect (Option Bool) :=
  match x.val,y.val with
  | .string s,.string t => textOrder s t
  | .bigint z,.string s => normal (BigString s (z < ·))
  | .string s,.bigint z => normal (BigString s (· < z))
  | _,_ => convertedOrder cfg x y

theorem primitive_order_eq (δ : Dispatch) (cfg : RealmOptions) (x y : Primitive) :
    coercion δ (primitiveLess cfg x y) = primitiveOrder cfg x y := by
  unfold primitiveLess primitiveOrder
  generalize x.val = u
  generalize y.val = v
  cases u <;> cases v <;> try exact converted_eq δ cfg x y
  · exact (textOrder_eq ..).symm
  · rename_i s z
    exact (bigString_eq s (· < z) (BigInt.lessThan · z) (fun _ => decide_eq_true_iff)).symm
  · rename_i z s
    exact (bigString_eq s (z < ·) (BigInt.lessThan z) (fun _ => decide_eq_true_iff)).symm

def less (δ : Dispatch) (r : Realm) (x y : Value) (leftFirst : Bool) : Effect (Option Bool) :=
  let toPrim := fun v => coercion δ (toPrimitive r.options v .number)
  if leftFirst then
    followed (toPrim x) fun a => followed (toPrim y) fun b => primitiveOrder r.options a b
  else
    followed (toPrim y) fun b => followed (toPrim x) fun a => primitiveOrder r.options a b

theorem run_less (δ : Dispatch) (r : Realm) (x y : Value) (leftFirst : Bool) :
    run δ (interpret (isLessThan r.options x y leftFirst)) = less δ r x y leftFirst := by
  cases leftFirst <;>
    simp only [isLessThan,less,ite_true,Bool.false_eq_true,ite_false,Bind.bind,run_coercion,
      coercion_bind,primitive_order_eq]

end Ecma262.ValueDomain.CompareAudit
