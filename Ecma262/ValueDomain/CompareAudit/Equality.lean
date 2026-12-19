module

public import Ecma262.ValueDomain.CompareAudit.Less

@[expose] public section

/-!
IsLooselyEqual (draft lines 5836–5869). Primitive comparisons have
no observable effects. Boolean arguments convert to 0 or 1. An object
paired with a string, symbol or numeric operand receives the default
hint. The web compatibility exception for null and undefined is
tested before requesting any object conversion.
-/

namespace Ecma262.ValueDomain.CompareAudit
open Grammar Grammar.StringNumeric
open Ecma262.Runtime Ecma262.Runtime.ReferenceRecords Ecma262.Runtime.OperatorsAudit

/-- Both numeric operands must denote the same extended real, so NaN
cannot compare equal and the two zeros share a single value. A BigInt
requires a mathematical integer even for Numbers far outside the safe
integer range. String conversions use the respective generated grammars. -/
def ConvertedEquality (cfg : RealmOptions) : Value → Value → Prop
  | .null,.undefined | .undefined,.null => True
  | .number a,.number b => Equal (.number a) (.number b)
  | .number n,.string s | .string s,.number n =>
    ∃ m, StringToNumber cfg.roundUp s m ∧ Equal (.number n) (.number m)
  | .bigint z,.string s | .string s,.bigint z => StringToBigInt s (some z)
  | .bigint z,.number n | .number n,.bigint z =>
    mathematical (.number n) = some (.ofInt z)
  | x,y => x = y

def PrimitiveEquality (cfg : RealmOptions) (x y : Value) :=
  ConvertedEquality cfg (booleanToNumber x) (booleanToNumber y)

theorem primitive_equality_iff (cfg : RealmOptions) (x y : Value) :
    PrimitiveEquality cfg x y ↔ loosePrimitives cfg x y = true := by
  unfold PrimitiveEquality loosePrimitives
  generalize booleanToNumber x = a
  generalize booleanToNumber y = b
  cases a <;> cases b <;>
    simp [ConvertedEquality,number_iff,bigint_iff,Value.isStrictlyEqual,Value.sameValue,
      Equal,number_equal_iff]
  all_goals cases ‹Number› <;>
    simp [mathematical,Real.ofInt,Real.ofTicks_inj,eq_comm]

theorem primitive_equality_symmetric (cfg : RealmOptions) (x y : Value) :
    PrimitiveEquality cfg x y ↔ PrimitiveEquality cfg y x := by
  unfold PrimitiveEquality
  generalize booleanToNumber x = a
  generalize booleanToNumber y = b
  cases a <;> cases b <;> first | rfl | exact eq_comm | exact equal_symm _ _

def truth (P : Prop) : Effect Bool := normal (fun b => b = true ↔ P)

theorem truth_eq (b : Bool) (ok : b = true ↔ P) : truth P = success b := by
  refine normal_eq b (fun z => ?_)
  rw [← ok]
  exact Bool.eq_iff_iff.symm.trans eq_comm

theorem equality_effect (cfg : RealmOptions) (x y : Value) :
    truth (PrimitiveEquality cfg x y) = success (loosePrimitives cfg x y) :=
  truth_eq _ (primitive_equality_iff cfg x y).symm

def webNull (cfg : RealmOptions) (o : ObjectId) : Prop :=
  cfg.web.enabled ∧ cfg.web.hasIsHTMLDDA o

def loose (δ : Dispatch) (r : Realm) (x y : Value) : Effect Bool :=
  match x,y with
  | .object a,.object b => truth (a = b)
  | .object o,.null | .object o,.undefined | .null,.object o | .undefined,.object o =>
    truth (webNull r.options o)
  | .object o,v => followed (coercion δ (toPrimitive r.options (.object o)))
      fun p => truth (PrimitiveEquality r.options p.val v)
  | v,.object o => followed (coercion δ (toPrimitive r.options (.object o)))
      fun p => truth (PrimitiveEquality r.options v p.val)
  | u,v => truth (PrimitiveEquality r.options u v)

theorem web_eq (cfg : RealmOptions) (o : ObjectId) :
    truth (webNull cfg o) = success (cfg.web.enabled && cfg.web.hasIsHTMLDDA o) :=
  truth_eq _ Bool.and_eq_true_iff

theorem id_eq (a b : ObjectId) : truth (a = b) = success (decide (a = b)) :=
  truth_eq _ decide_eq_true_iff

theorem run_loose (δ : Dispatch) (r : Realm) (x y : Value) :
    run δ (interpret (isLooselyEqual r.options x y)) = loose δ r x y := by
  cases x <;> cases y <;>
    simp only [loose,isLooselyEqual,run_coercion,Bind.bind,Pure.pure,coercion_bind,
      coercion,web_eq,id_eq,equality_effect]


theorem strict_same_type (cfg : RealmOptions) (x y : Value) (same : x.kind = y.kind) :
    isLooselyEqual cfg x y = .done (x.isStrictlyEqual y) := by
  cases x <;> cases y <;> first | contradiction | rfl | skip
  case boolean.boolean b c => cases b <;> cases c <;> rfl
  case «object».«object» a b =>
    simp only [isLooselyEqual,Pure.pure,Value.isStrictlyEqual,Value.sameValue,Value.object.injEq]

/-- Agreement with the recursive Boolean clauses, even when the other
operand is an object. Boolean conversion itself has no heap effect. -/
theorem boolean_left (cfg : RealmOptions) (b : Bool) (y : Value) :
    isLooselyEqual cfg (.boolean b) y = isLooselyEqual cfg (.number (boolNumber b)) y := by
  cases y <;> rfl

theorem boolean_right (cfg : RealmOptions) (x : Value) (b : Bool) :
    isLooselyEqual cfg x (.boolean b) = isLooselyEqual cfg x (.number (boolNumber b)) := by
  cases x <;> rfl

theorem truth_swap (cfg : RealmOptions) (x y : Value) :
    truth (PrimitiveEquality cfg x y) = truth (PrimitiveEquality cfg y x) :=
  congrArg truth (propext (primitive_equality_symmetric cfg x y))

/-- Swapping equality operands preserves all observations. There can
be at most one object conversion and its receiver and hint are unchanged. -/
theorem loose_symmetric (δ : Dispatch) (r : Realm) (x y : Value) :
    loose δ r x y = loose δ r y x := by
  cases x <;> cases y <;> first | rfl | exact truth_swap _ _ _ |
    (unfold loose; (try dsimp only); congr 1; funext p;exact truth_swap _ _ _) | skip
  exact congrArg truth (propext eq_comm)

end Ecma262.ValueDomain.CompareAudit
