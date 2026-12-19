module

public import Ecma262.Runtime.TypedFolds.Reduce

@[expose] public section

namespace Ecma262.Runtime.TypedFolds
open ReferenceRecords
open ArrayFolds (indices)
open ArrayFn (number)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {o : ObjectId} {cb a b v : Value} {h m f : Heap}
  {xs : List Nat} {n i : Nat} {d : Bool}

/-- The reduction callback always receives four arguments. In particular
a successful read of undefined still produces a Call. -/
inductive Calls (δ : Dispatch) (o : ObjectId) (cb : Value) :
    List Nat → Value → Heap → Value → Heap → Prop
  | nil {v : Value} {h : Heap} : Calls δ o cb [] v h v h
  | cons {i : Nat} {xs : List Nat} {h m z f : Heap} {a v b result : Value}
      (read : element δ o i h m (.ok v))
      (call : dispatchCall δ cb .undefined [a,v,number i,.object o] m z (.ok b))
      (rest : Calls δ o cb xs b z result f) : Calls δ o cb (i :: xs) a h result f

theorem Calls.continue {ys : List Nat}
    (pre : Calls δ o cb xs a h b m) (rest : fold δ o cb ys b m f out) :
    fold δ o cb (xs ++ ys) a h f out := by
  induction pre with
  | nil => exact rest
  | cons read call _ ih =>
    rw [List.cons_append,fold]
    exact .inl ⟨_,_,followed_ok.mpr ⟨_,_,read,call⟩,ih rest⟩

theorem fold_ok :
    fold δ o cb xs a h f (.ok b) ↔ Calls δ o cb xs a h b f := by
  constructor
  · induction xs generalizing h a with
    | nil => rintro ⟨rfl,eq⟩; cases eq; exact .nil
    | cons i xs ih =>
      rw [fold,followed_ok]
      rintro ⟨z,acc,one,rest⟩
      obtain ⟨m,v,get,call⟩ := followed_ok.mp one
      exact .cons get call (ih rest)
  · intro history
    rw [←List.append_nil xs]
    exact history.continue ⟨rfl,rfl⟩

theorem fold_error :
    fold δ o cb xs a h f (.error err) ↔
      ∃ prior i after acc z, xs = prior ++ i :: after ∧ Calls δ o cb prior a h acc z ∧
        (element δ o i z f (.error err) ∨
         ∃ m v, element δ o i z m (.ok v) ∧
           dispatchCall δ cb .undefined [acc,v,number i,.object o] m f (.error err)) := by
  constructor
  · induction xs generalizing h a with
    | nil => rintro ⟨_,eq⟩; contradiction
    | cons i xs ih =>
      rw [fold,followed_error]
      rintro (fail|⟨m,acc,one,rest⟩)
      · exact ⟨[],i,xs,a,h,rfl,.nil,followed_error.mp fail⟩
      obtain ⟨_,_,read,call⟩ := followed_ok.mp one
      obtain ⟨pre,j,post,b,z,rfl,history,failed⟩ := ih rest
      exact ⟨i::pre,j,post,b,z,rfl,.cons read call history,failed⟩
  · rintro ⟨pre,i,post,acc,z,rfl,history,bad⟩
    apply history.continue
    rw [fold,followed_error]
    exact .inl (followed_error.mpr bad)

theorem missing_ok :
    reduction δ o cb xs none h f (.ok v) ↔
      ∃ i rest m seed, xs = i :: rest ∧ element δ o i h m (.ok seed) ∧
        Calls δ o cb rest seed m v f := by
  cases xs
  · simp [reduction,ReferenceRecords.failure]
  · simp [reduction,followed_ok,fold_ok, and_assoc]

theorem missing_error :
    reduction δ o cb xs none h f (.error err) ↔
      (xs = [] ∧ f = h ∧ err = .fault .typeError) ∨
      (∃ i rest, xs = i :: rest ∧ (element δ o i h f (.error err) ∨
        ∃ m seed, element δ o i h m (.ok seed) ∧ fold δ o cb rest seed m f (.error err))) := by
  cases xs <;> simp [reduction,ReferenceRecords.failure,followed_error,and_assoc]

def callbacks (d : Bool) (n : Nat) (initial : Option Value) :=
  if initial.isSome then indices d n else (indices d n).drop 1

theorem order (d : Bool) (n : Nat) (init : Option Value) :
    (callbacks d n init).Nodup ∧
    (callbacks d n init).length = (if init.isSome then n else n-1) ∧
    ∀ j (atIndex : j < (callbacks d n init).length),
      let offset := if init.isSome then j else j+1
      (callbacks d n init)[j] = if d then n-offset-1 else offset := by
  cases init
  · simp only [callbacks,Option.isSome_none,Bool.false_eq_true,ite_false,List.length_drop,
      ArrayFolds.count]
    refine ⟨(ArrayFolds.once _ _).sublist (List.drop_sublist ..),True.intro,?_⟩
    intro j ok
    rw [List.getElem_drop,ArrayFolds.position,Nat.add_comm 1 j]
  · exact ⟨ArrayFolds.once d n,ArrayFolds.count d n,fun j ok => ArrayFolds.position d n j ok⟩

theorem callback_sequence
    (ran : reduction δ o cb (indices d n) init h f (.ok v)) :
    ∃ m a, (match init with
      | some seed => m = h ∧ a = seed
      | none => 0 < n ∧ element δ o (if d then n-1 else 0) h m (.ok a)) ∧
      Calls δ o cb (callbacks d n init) a m v f := by
  cases init with
  | some seed => exact ⟨h,seed,⟨rfl,rfl⟩,fold_ok.mp ran⟩
  | none =>
    obtain ⟨i,rest,m,a,eq,read,log⟩ := missing_ok.mp ran
    have count := ArrayFolds.count d n
    have length : 0 < (indices d n).length := by rw [eq]; simp
    have first := ArrayFolds.position d n 0 length
    simp only [eq] at first
    simp only [List.getElem_cons_zero,Nat.sub_zero] at first
    rw [count] at length
    refine ⟨m,a,⟨length,first ▸ read⟩,?_⟩
    unfold callbacks
    rw [eq]
    exact log

end Ecma262.Runtime.TypedFolds
