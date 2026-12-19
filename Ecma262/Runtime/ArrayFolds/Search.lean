module

public import Ecma262.Runtime.ArrayFolds.Find

@[expose] public section

namespace Ecma262.Runtime.ArrayFolds
open ArrayFn ReferenceRecords
open RegExpReplaceAudit (decimalKey readKey)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {pred thisArg : Value} {i n : Nat}
  {h f : Heap} {xs : List Nat} {result : FindRecord} {d : Bool}

theorem trial_ok :
    trial δ r o pred thisArg i h f (.ok answer) ↔
      ∃ k m v test, Index.Spelling k i ∧ readKey δ o k h m (.ok v) ∧
        dispatchCall δ pred thisArg [v,number i,.object o] m f (.ok test) ∧
        answer = if test.toBoolean r.options.web then some (hit i v) else none := by
  rw [trial,trialWith,followed_ok]
  constructor
  · rintro ⟨_,k,⟨rfl,_,eq,spell⟩,rest⟩
    cases eq
    obtain ⟨m,v,get,more⟩ := followed_ok.mp rest
    obtain ⟨_,test,call,rfl,eq⟩ := followed_ok.mp more
    exact ⟨_,_,_,_,spell,get,call,Except.ok.inj eq⟩
  · rintro ⟨k,m,v,test,spell,get,call,rfl⟩
    exact ⟨h,k,⟨rfl,k,rfl,spell⟩,followed_ok.mpr ⟨m,v,get,
      followed_ok.mpr ⟨_,test,call,rfl,rfl⟩⟩⟩

theorem trial_error :
    trial δ r o pred thisArg i h f (.error err) ↔
      ∃ k, Index.Spelling k i ∧
        (readKey δ o k h f (.error err) ∨
          ∃ m v, readKey δ o k h m (.ok v) ∧
            dispatchCall δ pred thisArg [v,number i,.object o] m f (.error err)) := by
  simp only [trial,trialWith,followed_error,decimalKey,success]
  grind

/-- A list of unsuccessful tests in actual traversal order. The heap
passed to the next read is the heap *after* the previous invocation. -/
inductive Rejected (δ : Dispatch) (r : Realm) (o : ObjectId) (pred thisArg : Value) :
    List Nat → Heap → Heap → Prop
  | nil {h : Heap} : Rejected δ r o pred thisArg [] h h
  | cons {i : Nat} {xs : List Nat} {h m f : Heap} (no : trial δ r o pred thisArg i h m (.ok none))
      (tail : Rejected δ r o pred thisArg xs m f) :
      Rejected δ r o pred thisArg (i :: xs) h f

theorem Rejected.continue {m : Heap} {before after : List Nat}
    (passed : Rejected δ r o pred thisArg before h m)
    (rest : search δ r o pred thisArg after m f out) :
    search δ r o pred thisArg (before ++ after) h f out := by
  induction passed with
  | nil => exact rest
  | cons no _ ih =>
    rw [List.cons_append,search,searchWith]
    exact .inl ⟨_,_,no,ih rest⟩

theorem search_ok :
    search δ r o pred thisArg xs h f (.ok result) ↔
      (Rejected δ r o pred thisArg xs h f ∧ result = miss) ∨
      (∃ before i after m, xs = before ++ i :: after ∧
        Rejected δ r o pred thisArg before h m ∧
        trial δ r o pred thisArg i m f (.ok (some result))) := by
  constructor
  · induction xs generalizing h with
    | nil =>
      rintro ⟨rfl,eq⟩
      exact .inl ⟨.nil,Except.ok.inj eq⟩
    | cons i xs ih =>
      rw [search,searchWith,followed_ok]
      rintro ⟨mid,answer,test,rest⟩
      cases answer with
      | some found =>
        obtain ⟨rfl,eq⟩ := rest
        cases eq
        exact .inr ⟨[],i,xs,_,rfl,.nil,test⟩
      | none =>
        rcases ih rest with ⟨passed,eq⟩|⟨pre,j,post,m,rfl,passed,found⟩
        · exact .inl ⟨.cons test passed,eq⟩
        · exact .inr ⟨i::pre,j,post,m,rfl,.cons test passed,found⟩
  · rintro (⟨passed,rfl⟩|⟨pre,i,post,m,rfl,passed,found⟩)
    · rw [←List.append_nil xs]
      exact passed.continue ⟨rfl,rfl⟩
    · apply passed.continue
      rw [search,searchWith]
      exact .inl ⟨_,_,found,rfl,rfl⟩

theorem search_error :
    search δ r o pred thisArg xs h f (.error err) ↔
    ∃ before i after m, xs = before ++ i :: after ∧
      Rejected δ r o pred thisArg before h m ∧ trial δ r o pred thisArg i m f (.error err) := by
  constructor
  · induction xs generalizing h with
    | nil => rintro ⟨_,impossible⟩; contradiction
    | cons i xs ih =>
      rw [search,searchWith,followed_error]
      rintro (fail|⟨mid,answer,test,rest⟩)
      · exact ⟨[],i,xs,_,rfl,.nil,fail⟩
      · cases answer
        · obtain ⟨pre,j,post,m,rfl,passed,fail⟩ := ih rest
          exact ⟨i::pre,j,post,m,rfl,.cons test passed,fail⟩
        · cases rest.2
  · rintro ⟨pre,i,post,m,rfl,passed,fail⟩
    apply passed.continue
    rw [search,searchWith,followed_error]
    exact .inl fail

/-- The successful result uses the value *before* the callback. The
snapshot bounds the returned index regardless of later growth. -/
theorem selected (safe : n < 2^53)
    (ran : search δ r o pred thisArg (indices d n) h f (.ok result)) :
    (Rejected δ r o pred thisArg (indices d n) h f ∧ result = miss) ∨
    (∃ pre i post m k z v test, indices d n = pre ++ i :: post ∧
      i < n ∧ Index.At (Number.ofInt i) i ∧ Index.Spelling k i ∧
      Rejected δ r o pred thisArg pre h m ∧ readKey δ o k m z (.ok v) ∧
      dispatchCall δ pred thisArg [v,number i,.object o] z f (.ok test) ∧
      test.toBoolean r.options.web = true ∧ result = hit i v) := by
  rcases search_ok.mp ran with all|⟨pre,i,post,m,eq,passed,found⟩
  · exact .inl all
  obtain ⟨k,z,v,test,spell,get,call,yes⟩ := trial_ok.mp found
  have lt := (visited d n i).mp (by rw [eq]; simp)
  split at yes
  · exact .inr ⟨_,_,_,_,_,_,_,_,eq,lt,Index.at_ofInt i (Nat.lt_trans lt safe),
      spell,passed,get,call,by assumption,Option.some.inj yes⟩
  · contradiction

end Ecma262.Runtime.ArrayFolds
