module

public import Ecma262.ValueDomain.CompareAudit.Equality

@[expose] public section

namespace Ecma262.ValueDomain.CompareAudit
open Grammar Grammar.StringNumeric
open Ecma262.Runtime Ecma262.Runtime.ReferenceRecords Ecma262.Runtime.OperatorsAudit

def Unordered (cfg : RealmOptions) (x y : Value) :=
  match x,y with
  | .string _,.string _ => False
  | .string s,.bigint _ | .bigint _,.string s => StringToBigInt s none
  | a,b => ∃ u v : Numeric, AsNumeric cfg a (some u) ∧ AsNumeric cfg b (some v) ∧
      (u = Numeric.number .nan ∨ v = Numeric.number .nan)

theorem converted_undefined (cfg : RealmOptions) (x y : Primitive) (h final : Heap) :
    convertedOrder cfg x y h final (.ok none) ↔
    final = h ∧ ∃ u v : Numeric, AsNumeric cfg x.val (some u) ∧ AsNumeric cfg y.val (some v) ∧
      (u = Numeric.number .nan ∨ v = Numeric.number .nan) := by
  constructor
  · rintro ⟨a,b,l,r,g⟩
    cases a <;> cases b <;> simp [numericOrder,ReferenceRecords.failure,normal,Order] at g
    exact ⟨g.1,_,_,l,r,g.2⟩
  rintro ⟨e,u,v,l,r,g⟩
  exact ⟨_,_,l,r,e,none,g,rfl⟩

theorem unordered_iff (cfg : RealmOptions) (x y : Primitive) (h final : Heap) :
    primitiveOrder cfg x y h final (.ok none) ↔ final = h ∧ Unordered cfg x.val y.val := by
  have c := converted_undefined cfg x y h final
  unfold primitiveOrder Unordered
  generalize x.val = a at *
  generalize y.val = b at *
  cases a <;> cases b <;> first | exact c | simp [textOrder,normal,BigString]

def HasSymbol (x y : Value) := x.kind = .symbol ∨ y.kind = .symbol

theorem symbol_iff (cfg : RealmOptions) (x : Primitive) :
    conversion cfg x.val = none ↔ x.val.kind = .symbol := by
  obtain ⟨x,h⟩ := x
  cases x <;> first | exact False.elim (h rfl) | simp [conversion,Value.kind]

theorem converted_error (cfg : RealmOptions) (x y : Primitive) (h final : Heap) (err : Abrupt) :
    convertedOrder cfg x y h final (.error err) ↔
    final = h ∧ err = .fault .typeError ∧ HasSymbol x.val y.val := by
  simp only [convertedOrder,asNumeric_iff,HasSymbol,← symbol_iff cfg x,← symbol_iff cfg y]
  cases conversion cfg x.val <;> cases conversion cfg y.val <;>
    simp [numericOrder,normal,ReferenceRecords.failure]

theorem primitive_error (cfg : RealmOptions) (x y : Primitive) (h final : Heap) (err : Abrupt) :
    primitiveOrder cfg x y h final (.error err) ↔
    final = h ∧ err = .fault .typeError ∧ HasSymbol x.val y.val := by
  have c := converted_error cfg x y h final err
  unfold primitiveOrder
  generalize x.val = a at *
  generalize y.val = b at *
  cases a <;> cases b <;> first | exact c | simp [textOrder,normal,HasSymbol,Value.kind]

theorem converted_unchanged (cfg : RealmOptions) (x y : Primitive) (h final : Heap)
    (out : Outcome (Option Bool)) :
    convertedOrder cfg x y h final out ↔ final = h ∧ convertedOrder cfg x y h h out := by
  refine ⟨?_,fun ⟨e,k⟩ => e.symm ▸ k⟩
  rintro ⟨a,b,l,r,g⟩
  have eq : final = h := by cases a <;> cases b <;> exact g.1
  subst final
  exact ⟨rfl,_,_,l,r,g⟩

theorem primitive_unchanged (cfg : RealmOptions) (x y : Primitive) (h final : Heap)
    (out : Outcome (Option Bool)) :
    primitiveOrder cfg x y h final out ↔ final = h ∧ primitiveOrder cfg x y h h out := by
  unfold primitiveOrder
  generalize x.val = a
  generalize y.val = b
  cases a <;> cases b <;> first | exact converted_unchanged .. | simp [textOrder,normal]

def toPrim (δ : Dispatch) (r : Realm) (x : Value) :=
  coercion δ (toPrimitive r.options x .number)

/-- Heap transitions in source evaluation order. The indices a,b are
always the primitives of x,y respectively, even for reversed order. -/
def Inputs (δ : Dispatch) (r : Realm) (x y : Value) (leftFirst : Bool)
    (h final : Heap) (a b : Primitive) : Prop :=
  if leftFirst then ∃ mid, toPrim δ r x h mid (.ok a) ∧ toPrim δ r y mid final (.ok b)
  else ∃ mid, toPrim δ r y h mid (.ok b) ∧ toPrim δ r x mid final (.ok a)

def Stopped (δ : Dispatch) (r : Realm) (first second : Value)
    (h final : Heap) (err : Abrupt) : Prop :=
  toPrim δ r first h final (.error err) ∨
    ∃ mid v, toPrim δ r first h mid (.ok v) ∧ toPrim δ r second mid final (.error err)

theorem less_normal (δ : Dispatch) (r : Realm) (x y : Value) (leftFirst : Bool)
    (h final : Heap) (result : Option Bool) :
    Runs δ h (interpret (isLessThan r.options x y leftFirst)) final (.ok result) ↔
      ∃ a b, Inputs δ r x y leftFirst h final a b ∧
        primitiveOrder r.options a b final final (.ok result) := by
  change run δ _ h final _ ↔ _
  rw [run_less]
  cases leftFirst <;>
    simp only [less,ite_true,Bool.false_eq_true,ite_false,followed_ok,Inputs,toPrim] <;>
    constructor
  · rintro ⟨mid,b,yStep,k,a,xStep,ok⟩
    have eq := ((primitive_unchanged ..).mp ok).1
    subst k;exact ⟨a,b,⟨mid,yStep,xStep⟩,ok⟩
  · rintro ⟨a,b,⟨mid,yStep,xStep⟩,ok⟩
    exact ⟨mid,b,yStep,final,a,xStep,ok⟩
  · rintro ⟨mid,a,xStep,k,b,yStep,ok⟩
    have eq := ((primitive_unchanged ..).mp ok).1
    subst k;exact ⟨a,b,⟨mid,xStep,yStep⟩,ok⟩
  · rintro ⟨a,b,⟨mid,xStep,yStep⟩,ok⟩
    exact ⟨mid,a,xStep,final,b,yStep,ok⟩

/-- The normal undefined result has exactly two sources after coercion,
namely invalid StringIntegerLiteral syntax or NaN from ToNumeric. -/
theorem less_undefined (δ : Dispatch) (r : Realm) (x y : Value) (leftFirst : Bool)
    (h final : Heap) :
    Runs δ h (interpret (isLessThan r.options x y leftFirst)) final (.ok none) ↔
      ∃ a b, Inputs δ r x y leftFirst h final a b ∧ Unordered r.options a.val b.val := by
  simp only [less_normal,unordered_iff,true_and]

/-- Both ToPrimitive calls precede the Symbol check. In particular,
even when the first primitive is a Symbol, the second object can throw
its own exception before ToNumeric would throw a TypeError. -/
theorem less_error (δ : Dispatch) (r : Realm) (x y : Value) (leftFirst : Bool)
    (h final : Heap) (err : Abrupt) :
    Runs δ h (interpret (isLessThan r.options x y leftFirst)) final (.error err) ↔
      (if leftFirst then Stopped δ r x y h final err else Stopped δ r y x h final err) ∨
      (err = .fault .typeError ∧
        ∃ a b, Inputs δ r x y leftFirst h final a b ∧ HasSymbol a.val b.val) := by
  change run δ _ h final _ ↔ _
  rw [run_less]
  cases leftFirst <;>
    simp only [less,ite_true,Bool.false_eq_true,ite_false,followed_error,Inputs,Stopped,
      toPrim,primitive_error] <;> constructor
  · rintro (e | ⟨mid,b,ys,e | ⟨k,a,xs,eq,errEq,symb⟩⟩)
    · exact .inl (.inl e)
    · exact .inl (.inr ⟨mid,b,ys,e⟩)
    · subst k
      exact .inr ⟨errEq,a,b,⟨mid,ys,xs⟩,symb⟩
  · rintro ((e | ⟨mid,b,ys,e⟩) | ⟨errEq,a,b,⟨mid,ys,xs⟩,symb⟩)
    · exact .inl e
    · exact .inr ⟨mid,b,ys,.inl e⟩
    · exact .inr ⟨mid,b,ys,.inr ⟨final,a,xs,rfl,errEq,symb⟩⟩
  · rintro (e | ⟨mid,a,xs,e | ⟨k,b,ys,eq,errEq,symb⟩⟩)
    · exact .inl (.inl e)
    · exact .inl (.inr ⟨mid,a,xs,e⟩)
    · subst k
      exact .inr ⟨errEq,a,b,⟨mid,xs,ys⟩,symb⟩
  · rintro ((e | ⟨mid,a,xs,e⟩) | ⟨errEq,a,b,⟨mid,xs,ys⟩,symb⟩)
    · exact .inl e
    · exact .inr ⟨mid,a,xs,.inl e⟩
    · exact .inr ⟨mid,a,xs,.inr ⟨final,b,ys,rfl,errEq,symb⟩⟩

def RequestsPrimitive : Value → Prop
  | .undefined | .null | .object _ => False
  | _ => True

theorem loose_error (δ : Dispatch) (r : Realm) (x y : Value) (h final : Heap) (err : Abrupt) :
    Runs δ h (interpret (isLooselyEqual r.options x y)) final (.error err) ↔
    (∃ o, x = .object o ∧ RequestsPrimitive y ∧
      coercion δ (toPrimitive r.options (.object o)) h final (.error err)) ∨
    (∃ o, y = .object o ∧ RequestsPrimitive x ∧
      coercion δ (toPrimitive r.options (.object o)) h final (.error err)) := by
  change run δ _ h final _ ↔ _
  rw [run_loose]
  cases x <;> cases y <;> simp [loose,RequestsPrimitive,truth,normal,followed_error]

end Ecma262.ValueDomain.CompareAudit
