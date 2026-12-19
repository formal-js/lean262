module

public import Ecma262.Runtime.TypedSorting.Local
public import Ecma262.Runtime.TypedCopy.Species

@[expose] public section

namespace Ecma262.Runtime.TypedSorting
open ReferenceRecords OperatorsAudit
open Ecma262.Runtime.Sort (Mode Prepared)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {i : Nat} {mode : Mode}
  {recv cmp v : Value} {h z : Heap} {items : List Value} {e : Abrupt}

def ready (δ : Dispatch) (r : Realm) (mode : Mode) (recv : Value) : Effect Prepared :=
  followed (TypedIndex.validate δ recv) fun w =>
    if mode = .copy then
      followed (TypedCopy.sameType δ r w.obj w.length) fun a => success ⟨w.obj,w.length,a⟩
    else success ⟨w.obj,w.length,w.obj⟩

/-- The comparator check precedes validation and the length snapshot.
Only the copying variant constructs a new typed view, using the original
element type's intrinsic constructor before any index reads. -/
def setup (δ : Dispatch) (r : Realm) (mode : Mode) (recv cmp : Value) : Effect Prepared :=
  if cmp ≠ .undefined then
    followed (slot Cell.callable cmp) fun yes =>
      if yes then ready δ r mode recv else failure .typeError
  else ready δ r mode recv

theorem prepare_eq : run δ (TypedFn.prepareSort r mode recv cmp) = setup δ r mode recv cmp := by
  simp only [TypedFn.prepareSort,ArrayFn.checkCallback,setup,ready,Bind.bind,pure,run_if,
    run_bind,run_callable,TypedIndex.run_validate,TypedCopy.run_sameType,run_done,beq_iff_eq,
    run_raise,followed_assoc,followed_success]
  split
  · congr 1; funext yes; cases yes <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,
        followed_success,followed_failure]
  · rfl

def store (δ : Dispatch) (r : Realm) (o : ObjectId) (i : Nat) : List Value → Effect Value
  | [] => success (.object o)
  | v :: vs => followed (TypedIndex.setElement δ r o (.ofInt i) v) fun _ =>
      store δ r o (i+1) vs

theorem write_eq : run δ (TypedFn.writeList r o items) = store δ r o 0 items := by
  suffices ∀ i, run δ (writeFrom r o i items) = store δ r o i items from this 0
  induction items with
  | nil => intro i; rw [store]; exact run_done _
  | cons v vs ih =>
    intro i
    rw [write_cons,run_bind,TypedIndex.run_set,store]
    simp only [ih]

/-- Live validity is rechecked at every destination after comparison. -/
inductive Writes (δ : Dispatch) (r : Realm) (o : ObjectId) :
    Nat → List Value → Heap → Heap → Prop
  | nil {i : Nat} {h : Heap} : Writes δ r o i [] h h
  | cons {i : Nat} {v : Value} {vs : List Value} {h m z : Heap}
      (first : TypedIndex.setElement δ r o (.ofInt i) v h m (.ok ()))
      (rest : Writes δ r o (i+1) vs m z) : Writes δ r o i (v::vs) h z

theorem store_ok : store δ r o i items h z (.ok v) ↔ Writes δ r o i items h z ∧ v = .object o := by
  induction items generalizing h i with
  | nil =>
    rw [store]
    constructor
    · rintro ⟨rfl,eq⟩; exact ⟨.nil,Except.ok.inj eq⟩
    · rintro ⟨trace,rfl⟩; cases trace; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [store,followed_ok]
    constructor
    · rintro ⟨_,⟨⟩,first,more⟩
      have rest := ih.mp more
      exact ⟨.cons first rest.1,rest.2⟩
    · rintro ⟨trace,rfl⟩
      cases trace with
      | cons first rest => exact ⟨_,_,first,ih.mpr ⟨rest,rfl⟩⟩

theorem store_error : store δ r o i items h z (.error e) ↔
    ∃ before x later mid, items = before ++ x :: later ∧ Writes δ r o i before h mid ∧
      TypedIndex.setElement δ r o (.ofInt (i + before.length : Nat)) x mid z (.error e) := by
  induction items generalizing h i with
  | nil => simp [store,success]
  | cons v vs ih =>
    rw [store,followed_error]
    constructor
    · rintro (first|⟨_,⟨⟩,first,more⟩)
      · exact ⟨[],v,vs,_,rfl,.nil,first⟩
      obtain ⟨before,x,later,m,rfl,prior,fail⟩ := ih.mp more
      exact ⟨v::before,x,later,m,rfl,.cons first prior,by
        simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using fail⟩
    · rintro ⟨(_|⟨y,ys⟩),x,later,m,eq,prior,fail⟩
      · cases eq; cases prior; exact .inl fail
      simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      cases prior with
      | cons first rest =>
        exact .inr ⟨_,_,first,ih.mpr ⟨ys,_,_,m,rfl,rest,by
          simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using fail⟩⟩

theorem invalid_ok {tv : TypedArraySlots} {x : Number}
    (view : TypedIndex.slots o h h (.ok tv)) (fit : Fits tv.element v)
    (invalid : TypedIndex.valid δ o x h h (.ok false)) :
    TypedIndex.setElement δ r o x v h h (.ok ()) := by
  obtain ⟨num,valid,rfl⟩ := fit
  refine .inl ⟨_,_,view,.inl ⟨h,num,?_,.inl ⟨_,_,invalid,rfl,rfl⟩⟩⟩
  cases num <;> simp only [Buffer.Element.compatible] at valid
  all_goals simp only [TypedIndex.convert,valid,Bool.false_eq_true,ite_false,ite_true,typedValue]
  all_goals exact .inl ⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩

end Ecma262.Runtime.TypedSorting
