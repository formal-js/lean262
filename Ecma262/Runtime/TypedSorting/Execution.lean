module

public import Ecma262.Runtime.TypedSorting.Write

@[expose] public section

namespace Ecma262.Runtime.TypedSorting
open ArraySorting (Reads gather fetch collect_eq gather_ok gather_error)
open ReferenceRecords
open Ecma262.Runtime.Sort
open SortDispatch (Admissible)
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {policy : Policy} {r : Realm} {cmp recv : Value} {o : ObjectId}
    {h m z : Heap} {out : Outcome Value} {v : Value} {e : Abrupt}
    {n : Nat} {mode : Mode} {st : Prepared} {items sorted : List Value}

def indexed (δ : Dispatch) (policy : Policy) (r : Realm) (cmp : Value)
    (o : ObjectId) (n : Nat) : Effect (List Value) :=
  followed (gather δ o .readThrough 0 n []) (compared δ policy r o cmp)

theorem indexed_iff :
    SortIndexedProperties δ policy o n (TypedFn.compareObserved r cmp) .readThrough false
      h z answer ↔ indexed δ policy r cmp o n h z answer := by
  constructor
  · intro exec
    cases exec with
    | failed fail =>
      exact .inr ⟨_,by rw [← collect_eq]; exact fail,rfl⟩
    | sorted gather sort =>
      exact .inl ⟨_,_,by rw [← collect_eq]; exact gather,compared_iff.mp sort⟩
  · rintro (⟨_,_,read,rest⟩|⟨_,bad,rfl⟩)
    · rw [← collect_eq] at read
      exact .sorted read (compared_iff.mpr rest)
    · rw [← collect_eq] at bad
      exact .failed bad

def operation (δ : Dispatch) (policy : Policy) (r : Realm) (mode : Mode)
    (recv cmp : Value) : Effect Value :=
  followed (setup δ r mode recv cmp) fun st =>
  followed (indexed δ policy r cmp st.obj st.length) fun sorted =>
    store δ r st.destination 0 sorted

theorem evaluation_iff :
    TypedFn.SortEvaluation δ policy r mode recv cmp h z out ↔
      operation δ policy r mode recv cmp h z out := by
  constructor
  · intro exec
    cases exec with
    | prepareError fail => exact .inr ⟨_,by rw [← prepare_eq]; exact fail,rfl⟩
    | sortError first fail =>
      exact .inl ⟨_,_,by rw [← prepare_eq]; exact first,.inr ⟨_,indexed_iff.mp fail,rfl⟩⟩
    | write first sort finish =>
      exact .inl ⟨_,_,by rw [← prepare_eq]; exact first,
        .inl ⟨_,_,indexed_iff.mp sort,by dsimp only; rw [← write_eq]; exact finish⟩⟩
  · rintro (⟨_,_,first,(⟨_,_,sort,finish⟩|⟨_,bad,rfl⟩)⟩|⟨_,bad,rfl⟩)
    · rw [← prepare_eq] at first
      rw [← write_eq] at finish
      exact .write first (indexed_iff.mpr sort) finish
    · rw [← prepare_eq] at first
      exact .sortError first (indexed_iff.mpr bad)
    · rw [← prepare_eq] at bad
      exact .prepareError bad

theorem normal :
    operation δ policy r mode recv cmp h z (.ok v) ↔
      ∃ m st start items after sorted,
        setup δ r mode recv cmp h m (.ok st) ∧
        Reads δ st.obj .readThrough 0 st.length m start items ∧
        compared δ policy r st.obj cmp items start after (.ok sorted) ∧
        Writes δ r st.destination 0 sorted after z ∧ v = .object st.destination := by
  simp only [operation,indexed,OperatorsAudit.followed_assoc]
  simp only [followed_ok,store_ok,gather_ok,List.nil_append]
  constructor
  · rintro ⟨m,st,beginSort,start,items,⟨_,reads,rfl⟩,after,sorted,sort,write⟩
    exact ⟨_,_,_,_,_,_,beginSort,reads,sort,write⟩
  · rintro ⟨_,_,_,_,_,_,beginSort,reads,sort,write⟩
    exact ⟨_,_,beginSort,_,_,⟨_,reads,rfl⟩,_,_,sort,write⟩

/-- Four failure stages. A read failure prevents all comparisons.
A comparison failure prevents all write-back. A raw dispatch can also fail during
write-back, after all successful earlier stores. -/
theorem abrupt :
    operation δ policy r mode recv cmp h z (.error e) ↔
      setup δ r mode recv cmp h z (.error e) ∨
      ∃ m st, setup δ r mode recv cmp h m (.ok st) ∧
        ((∃ i < st.length, ∃ t vs, Reads δ st.obj .readThrough 0 i m t vs ∧
          fetch δ st.obj .readThrough i t z (.error e)) ∨
        ∃ start items, Reads δ st.obj .readThrough 0 st.length m start items ∧
          (compared δ policy r st.obj cmp items start z (.error e) ∨
          ∃ after sorted, compared δ policy r st.obj cmp items start after (.ok sorted) ∧
            ∃ before x later mid, sorted = before ++ x :: later ∧
              Writes δ r st.destination 0 before after mid ∧
              TypedIndex.setElement δ r st.destination (.ofInt before.length) x mid z (.error e))) := by
  simp only [operation,indexed,OperatorsAudit.followed_assoc]
  simp only [followed_error,store_error,gather_error,Nat.zero_add,gather_ok,List.nil_append]
  simp

theorem body (allowed : Admissible δ policy) (copy : Bool) :
    run δ (sortBuiltin r true copy recv cmp) =
      operation δ policy r (if copy then .copy else .inPlace) recv cmp := by
  funext h z out
  apply propext
  rw [← evaluation_iff]
  exact allowed.iff_evaluation ⟨r,true,if copy then .copy else .inPlace,recv,cmp⟩

end Ecma262.Runtime.TypedSorting
