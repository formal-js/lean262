module

public import Ecma262.Runtime.TypedMoves.Algorithms

@[expose] public section

namespace Ecma262.Runtime.TypedMoves
open ReferenceRecords TypedIndex ArrayMoves
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {δ : Dispatch} {r : Realm} {h m q u z initial : Heap} {o : ObjectId}
  {w after : TypedWitness} {first last dst : Nat} {v : Numeric}
  {recv value target start stop : Value}

/-- The second check rejects either a detached buffer or a view outside
a resized buffer, using the heap left by the last conversion. -/
theorem invalid (seen : witness δ o .sc h z (.ok w)) (bad : w.outOfBounds = true) :
    bounds δ o h z (.error (.fault .typeError)) := by
  refine .inl ⟨_,_,seen,?_⟩
  simp only [bad,ite_true]
  exact ⟨rfl,rfl⟩

theorem live (pass : bounds δ o h z (.ok w)) :
    witness δ o .sc h z (.ok w) ∧ w.outOfBounds = false := by
  obtain ⟨mid,view,fetched,rest⟩ := followed_ok.mp pass
  split at rest
  · cases rest.2
  · rename_i ok
    obtain ⟨rfl,eq⟩ := rest
    cases eq
    exact ⟨fetched,Bool.eq_false_iff.mpr ok⟩

theorem detached (found : h.objects o = some c) (typed : c.typedArray = some view)
    (back : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (gone : b.data = none) : bounds δ o h h (.error (.fault .typeError)) := by
  apply invalid (w := ⟨o,view,none⟩) _ rfl
  refine .inl ⟨_,_,?_,.inl ⟨_,_,ViewConstructors.hasSlots (δ := δ) back slot,?_⟩⟩
  · rw [← run_slots (δ := δ)]
    exact Uint8Audit.typedSlots found typed
  · simp only [BufferSlots.detached,gone,Option.isNone_none,ite_true]
    exact ⟨rfl,rfl⟩

theorem fill_invalid (valid : validate δ recv initial h (.ok w))
    (numeric : convert δ r w.view.element value h m (.ok v))
    (beginAt : clamped δ r start w.length m q (.ok first))
    (endAt : finishAt δ r stop w.length q u (.ok last))
    (bad : bounds δ w.obj u z (.error e)) :
    Runs δ initial (TypedFn.fill r recv value start stop) z (.error e) := by
  change run δ _ _ _ _
  rw [fill_eq]
  exact .inl ⟨_,_,valid,.inl ⟨_,_,numeric,.inl ⟨_,_,beginAt,.inl ⟨_,_,endAt,.inr ⟨_,bad,rfl⟩⟩⟩⟩⟩

theorem fill_conversion_error (valid : validate δ recv initial h (.ok w))
    (bad : convert δ r w.view.element value h z (.error e)) :
    Runs δ initial (TypedFn.fill r recv value start stop) z (.error e) := by
  change run δ _ _ _ _
  rw [fill_eq]
  exact .inl ⟨_,_,valid,.inr ⟨_,bad,rfl⟩⟩

/-- The count test is made *after* all three conversions. In this case
there is no second access to the object at all, even if a conversion
detached the buffer or made the view invalid. -/
theorem copy_skip (valid : validate δ recv initial h (.ok w))
    (to : clamped δ r target w.length h m (.ok dst))
    (beginAt : clamped δ r start w.length m q (.ok first))
    (endAt : finishAt δ r stop w.length q z (.ok last))
    (empty : span w.length first dst last ≤ 0) :
    Runs δ initial (TypedFn.copyWithin r recv target start stop) z (.ok recv) := by
  change run δ _ _ _ _
  rw [copyWithin_eq]
  refine .inl ⟨_,_,valid,.inl ⟨_,_,to,.inl ⟨_,_,beginAt,.inl ⟨_,_,endAt,?_⟩⟩⟩⟩
  simp only [copyRest,Int.toNat_eq_zero.mpr empty,Nat.lt_irrefl,ite_false]
  exact ⟨rfl,rfl⟩

theorem copy_invalid (valid : validate δ recv initial h (.ok w))
    (to : clamped δ r target w.length h m (.ok dst))
    (beginAt : clamped δ r start w.length m q (.ok first))
    (endAt : finishAt δ r stop w.length q u (.ok last))
    (active : 0 < span w.length first dst last)
    (bad : bounds δ w.obj u z (.error e)) :
    Runs δ initial (TypedFn.copyWithin r recv target start stop) z (.error e) := by
  change run δ _ _ _ _
  rw [copyWithin_eq]
  refine .inl ⟨_,_,valid,.inl ⟨_,_,to,.inl ⟨_,_,beginAt,.inl ⟨_,_,endAt,?_⟩⟩⟩⟩
  dsimp only [copyRest]
  rw [ite_eq_left (by omega)]
  exact .inr ⟨_,bad,rfl⟩

theorem copy_shrunk_empty (valid : validate δ recv initial h (.ok w))
    (to : clamped δ r target w.length h m (.ok dst))
    (beginAt : clamped δ r start w.length m q (.ok first))
    (endAt : finishAt δ r stop w.length q u (.ok last))
    (active : 0 < span w.length first dst last)
    (again : bounds δ w.obj u z (.ok after))
    (shrank : after.length ≤ first ∨ after.length ≤ dst) :
    Runs δ initial (TypedFn.copyWithin r recv target start stop) z (.ok recv) := by
  change run δ _ _ _ _
  rw [copyWithin_eq]
  refine .inl ⟨_,_,valid,.inl ⟨_,_,to,.inl ⟨_,_,beginAt,.inl ⟨_,_,endAt,?_⟩⟩⟩⟩
  dsimp only [copyRest]
  rw [ite_eq_left (by omega)]
  refine .inl ⟨_,_,again,?_⟩
  have empty (count : Nat) : (retained count after.length first dst).toNat = 0 := by
    rw [retained_nat]; omega
  simp only [copyRange,bytes,empty,Nat.zero_mul,walk,followed_success]
  exact ⟨rfl,rfl⟩

end Ecma262.Runtime.TypedMoves
