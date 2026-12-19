module

public import Ecma262.Runtime.ArrayMoves.Dense

@[expose] public section

namespace Ecma262.Runtime.ArrayMoves
open ReferenceRecords Index

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {h z : Heap}
  {src dst len last i j count : Nat} {k l : Key} {choice : NumericText.Choice}

/-- A formatting choice cannot alter the object key in the range
observable by LengthOfArrayLike, including non-array integer indices. -/
theorem position (idx : IntegerIndex choice k i) : render i = success k := by
  have small := ((integer_iff _ _ _).mp idx).2
  have unique (s : JSString) (fmt : Number.ToString (.ofInt i) decimal s) : .str s = k :=
    integer_unique_key (choice := choice)
      ((integer_iff _ _ _).mpr ⟨⟨s,rfl,Index.ofInt_digits i small fmt⟩,small⟩) idx
  funext h z result
  apply propext
  constructor
  · rintro ⟨rfl,s,fmt,rfl⟩
    exact ⟨rfl,congrArg Except.ok (unique s fmt)⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨s,fmt⟩ := Number.ToString.total (.ofInt i) decimal
    exact ⟨rfl,s,fmt,congrArg Except.ok (unique s fmt).symm⟩

theorem fill_key (idx : IntegerIndex choice k i) :
    fillAt δ o v i = put δ o k v := by
  rw [fillAt,position idx,followed_success]

theorem reverse_keys (lo : IntegerIndex choice k i)
    (hi : IntegerIndex choice l (len - i - 1)) :
    reverseAt δ o len i =
      followed (lookup δ o k) (fun x => followed (lookup δ o l) (swap δ o k l x)) := by
  simp only [reverseAt,position lo,position hi,followed_success]

theorem copy_keys (fromKey : IntegerIndex choice k (src + offset src dst count i))
    (toKey : IntegerIndex choice l (dst + offset src dst count i)) :
    copyAt δ o src dst count i = transfer δ o k l := by
  simp only [copyAt,move,position fromKey,position toKey,followed_success]

theorem disjoint_keys (before : i < j) (active : j < count)
    (earlier : IntegerIndex choice k (dst + offset src dst count i))
    (later : IntegerIndex choice l (src + offset src dst count j)) : k ≠ l := by
  rintro rfl
  exact no_overwrite before active (integer_unique_value earlier later)

theorem concrete_step (snapshot : ArrayPublic.receiver δ r recv h z (.ok (o,len)))
    (endAt : finishAt δ r stop len m u (.ok last))
    (active : i < (span len src dst last).toNat) :
    let count := (span len src dst last).toNat
    ∃ k l, IntegerIndex r.options.roundUp k (src + offset src dst count i) ∧
      IntegerIndex r.options.roundUp l (dst + offset src dst count i) ∧
      copyAt δ o src dst count i = transfer δ o k l := by
  have bound := ArrayPublic.bound snapshot
  obtain ⟨_,read,write⟩ := offset_bounds (finish_le endAt) active
  obtain ⟨k,left⟩ := for_every_integer r.options.roundUp _ (Nat.lt_trans read bound)
  obtain ⟨l,right⟩ := for_every_integer r.options.roundUp _ (Nat.lt_trans write bound)
  exact ⟨k,l,left,right,copy_keys left right⟩

/-- All normal transfers, split at HasProperty. A false HasProperty still
requires a successful Delete even when the destination was itself absent. -/
theorem transfer_ok :
    transfer δ o k l h z (.ok ()) ↔
      (∃ mid, method δ o (.has k) h mid (.ok false) ∧ method δ o (.delete l) mid z (.ok true)) ∨
      (∃ mid after v, method δ o (.has k) h mid (.ok true) ∧
        method δ o (.get k (.object o)) mid after (.ok v) ∧
        method δ o (.set l v (.object o)) after z (.ok true)) := by
  rw [transfer,followed_ok]
  constructor
  · rintro ⟨mid,(_|_),test,rest⟩
    · exact .inl ⟨_,test,update_ok.mp rest⟩
    · obtain ⟨_,_,read,write⟩ := followed_ok.mp rest
      exact .inr ⟨_,_,_,test,read,update_ok.mp write⟩
  · rintro (⟨_,test,del⟩ | ⟨_,_,_,test,read,write⟩)
    · exact ⟨_,_,test,update_ok.mpr del⟩
    · exact ⟨_,_,test,.inl ⟨_,_,read,update_ok.mpr write⟩⟩

theorem transfer_error :
    transfer δ o k l h z (.error e) ↔
      method δ o (.has k) h z (.error e) ∨
      (∃ mid, method δ o (.has k) h mid (.ok false) ∧
        update δ o (.delete l) mid z (.error e)) ∨
      (∃ mid, method δ o (.has k) h mid (.ok true) ∧
        (method δ o (.get k (.object o)) mid z (.error e) ∨
          ∃ after v, method δ o (.get k (.object o)) mid after (.ok v) ∧
            put δ o l v after z (.error e))) := by
  rw [transfer,followed_error]
  apply or_congr_right
  constructor
  · rintro ⟨mid,(_|_),test,rest⟩
    · exact .inl ⟨_,test,rest⟩
    · exact .inr ⟨_,test,followed_error.mp rest⟩
  · rintro (⟨_,test,del⟩ | ⟨_,test,rest⟩)
    · exact ⟨_,_,test,del⟩
    · exact ⟨_,_,test,followed_error.mpr rest⟩

theorem missing :
    lookup δ o k h z (.ok none) ↔ method δ o (.has k) h z (.ok false) := by
  rw [lookup,followed_ok]
  constructor
  · rintro ⟨_,(_|_),test,rest⟩
    · obtain ⟨rfl,_⟩ := rest; exact test
    · obtain ⟨_,_,_,_,bad⟩ := followed_ok.mp rest; cases bad
  · exact fun p => ⟨_,_,p,rfl,rfl⟩

theorem present :
    lookup δ o k h z (.ok (some v)) ↔
    ∃ mid, method δ o (.has k) h mid (.ok true) ∧
      method δ o (.get k (.object o)) mid z (.ok v) := by
  rw [lookup,followed_ok]
  constructor
  · rintro ⟨_,(_|_),test,rest⟩
    · cases rest.2
    · obtain ⟨_,_,read,rfl,eq⟩ := followed_ok.mp rest
      cases eq
      exact ⟨_,test,read⟩
  · rintro ⟨mid,test,read⟩
    exact ⟨_,_,test,.inl ⟨_,_,read,rfl,rfl⟩⟩

end Ecma262.Runtime.ArrayMoves
