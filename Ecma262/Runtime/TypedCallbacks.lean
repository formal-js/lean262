module

public import Ecma262.Runtime.TypedCallbacks.Species
public import Ecma262.Runtime.TypedCallbacks.Concrete

@[expose] public section

namespace Ecma262.Runtime.TypedCallbacks
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items cb thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

open ArgumentAudit (iteratorFrom Collect)
variable {xs : List Value} {e : Abrupt} {source : Value}

/-- A materialized list is converted and written in ascending order.
The post-conversion buffer and validity test at each index belong to
the heap left by its mapper, even if the result aliases the source. -/
inductive Written (δ : Dispatch) (r : Realm) (target : ObjectId) (cb thisArg : Value) :
    Nat → Heap → List Value → Heap → Prop
  | nil {h : Heap} {i : Nat} : Written δ r target cb thisArg i h [] h
  | cons {i : Nat} {h m z last : Heap} {x y : Value} {rest : List Value}
      (map : ArrayFrom.mapped δ cb thisArg x i h m (.ok y))
      (put : TypedIndex.setElement δ r target (.ofInt i) y m z (.ok ()))
      (tail : Written δ r target cb thisArg (i+1) z rest last) :
      Written δ r target cb thisArg i h (x :: rest) last

theorem emit_ok : emit δ r t cb thisArg i xs h final (.ok v) ↔
    v = .object t ∧ Written δ r t cb thisArg i h xs final := by
  induction xs generalizing i h with
  | nil =>
    constructor
    · rintro ⟨rfl,eq⟩; cases eq; exact ⟨rfl,.nil⟩
    · rintro ⟨rfl,steps⟩; cases steps; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [emit,store,TypedIndex.run_set,followed_ok,ih]
    constructor
    · rintro ⟨_,_,map,_,_,put,rfl,tail⟩
      exact ⟨rfl,.cons map put tail⟩
    · rintro ⟨rfl,steps⟩
      cases steps with
      | cons map put tail => exact ⟨_,_,map,_,_,put,rfl,tail⟩

/-- Every abrupt emission consists of a completed prefix followed by
one failing mapper or one failing element conversion/store. Neither the
rest of the values nor the already-consumed iterator are consulted. -/
theorem emit_error : emit δ r t cb thisArg i xs h final (.error e) ↔
    ∃ before x after m, xs = before ++ x :: after ∧ Written δ r t cb thisArg i h before m ∧
      (ArrayFrom.mapped δ cb thisArg x (i+before.length) m final (.error e) ∨
        ∃ z y, ArrayFrom.mapped δ cb thisArg x (i+before.length) m z (.ok y) ∧
          TypedIndex.setElement δ r t (.ofInt (↑(i+before.length) : Int)) y z final (.error e)) := by
  constructor
  · induction xs generalizing i h with
    | nil => rintro ⟨_,bad⟩; contradiction
    | cons x xs ih =>
      simp only [emit,store,TypedIndex.run_set,followed_error]
      rintro (bad|⟨m,y,map,bad|⟨z,_,put,rest⟩⟩)
      · exact ⟨[],_,_,_,rfl,.nil,.inl bad⟩
      · exact ⟨[],_,_,_,rfl,.nil,.inr ⟨_,_,map,bad⟩⟩
      · obtain ⟨before,v,after,f,rfl,trail,fail⟩ := ih rest
        refine ⟨x :: before,v,after,f,rfl,.cons map put trail,?_⟩
        rw [show i + (x :: before).length = i + 1 + before.length by simp; omega]
        exact fail
  · rintro ⟨before,x,after,m,rfl,trail,bad⟩
    induction trail with
    | nil =>
      simp only [List.nil_append,emit,store,TypedIndex.run_set,followed_error]
      exact bad.imp_right (by rintro ⟨_,_,map,put⟩; exact ⟨_,_,map,.inl put⟩)
    | @cons i h mid z last v ans rest map put _ ih =>
      rw [List.cons_append,emit]
      unfold store
      simp only [TypedIndex.run_set]
      refine .inl ⟨_,_,map,.inl ⟨_,_,put,ih ?_⟩⟩
      rw [show i + (v :: rest).length = i + 1 + rest.length by simp; omega] at bad
      exact bad

theorem iterable_ok : consume δ r fn source cb thisArg (some o) h final (.ok v) ↔
    ∃ m it z xs f t, iteratorFrom δ source o h m (.ok it) ∧
      Collect δ r it [] m z (.ok xs) ∧ create δ fn xs.length z f (.ok t) ∧
      v = .object t ∧ Written δ r t cb thisArg 0 f xs final := by
  simp only [consume,followed_ok,emit_ok]
  constructor
  · rintro ⟨_,_,get,_,_,collect,_,_,make,result⟩
    exact ⟨_,_,_,_,_,_,get,collect,make,result⟩
  · rintro ⟨_,_,_,_,_,_,get,collect,make,result⟩
    exact ⟨_,_,get,_,_,collect,_,_,make,result⟩

theorem iterable_error : consume δ r fn source cb thisArg (some o) h final (.error e) ↔
    iteratorFrom δ source o h final (.error e) ∨
    ∃ m it, iteratorFrom δ source o h m (.ok it) ∧
      (Collect δ r it [] m final (.error e) ∨
      ∃ z xs, Collect δ r it [] m z (.ok xs) ∧
        (create δ fn xs.length z final (.error e) ∨
        ∃ f t, create δ fn xs.length z f (.ok t) ∧
          emit δ r t cb thisArg 0 xs f final (.error e))) := by
  simp only [consume,followed_error]

theorem filter_written {a : Visit} (filter : a.mode = .filter) :
    scan δ a i len [] h final (.ok v) ↔
      ∃ log m, log.length = len ∧ Prefix δ a i h log m ∧
        ∃ z t, Runs δ m (typedArraySpeciesCreate a.realm a.obj
          [.number (.ofInt (retained a.realm log).length)]) z (.ok t) ∧
          v = .object t ∧ Written δ a.realm t .undefined .undefined 0 z (retained a.realm log) final := by
  simp only [filter_iff filter,emit_ok]

end Ecma262.Runtime.TypedCallbacks
