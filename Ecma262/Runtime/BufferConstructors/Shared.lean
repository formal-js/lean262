module

public import Ecma262.Runtime.BufferConstructors.Local

@[expose] public section

namespace Ecma262.Runtime.BufferConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open DataBlocks Sharing
open Sharing.Allocation (assign_iff split)

variable {δ : Dispatch} {r : Realm} {h mid base final : Heap} {o p nt : ObjectId}
  {c : Cell} {b : BufferSlots} {n cap i d : Nat} {limit : Option Nat}

def fixedMid (p : ObjectId) (d n : Nat) :=
  {(blank p true none).initializeSlots ["ArrayBufferData"] with buffer := some {data := some (.shared d n)}}

def fixedReady (base : Heap) (o p : ObjectId) (d n : Nat) :=
  ((initialized (base.set o (blank p true none)) d n).set o (fixedMid p d n)).set o
    (filled p {data := some (.shared d n),byteLength := n})

theorem fixed_iff :
    Runs δ h (allocateSharedArrayBuffer r nt n none) final (.ok o) ↔
    ∃ base p d, Runs δ h (getPrototypeFromConstructor r nt Realm.sharedArrayBufferProto)
      base (.ok p) ∧ base.objects o = none ∧
      δ.host.canAllocate (base.set o (blank p true none)) n true = true ∧
      base.sharedBlocks d = none ∧ final = fixedReady base o p d n := by
  unfold allocateSharedArrayBuffer
  simp only [Option.any_none,Bool.false_eq_true,ite_false]
  constructor
  · intro run
    obtain ⟨_,obj,made,tail⟩ := split run
    obtain ⟨base,p,getter,fresh,rfl⟩ := Instances.constructor_iff.mp made
    obtain ⟨_,_,first,tail⟩ := split tail
    have yes := (create_shared _).mp first
    split at yes
    case isFalse => cases yes.2
    rename_i room
    obtain ⟨d,free,rfl,eq⟩ := yes
    cases eq
    obtain ⟨_,_,init,tail⟩ := split tail
    obtain ⟨cell,seen,rfl,_⟩ := (assign_iff _).mp init
    have same := Option.some.inj ((Heap.get_set base obj (blank p true none)).symm.trans seen)
    subst cell
    obtain ⟨_,_,init,tail⟩ := split tail
    obtain ⟨_,seen,rfl,_⟩ := (assign_iff _).mp init
    rw [Allocation.assign,Heap.get_set] at seen
    cases seen
    cases tail
    exact ⟨_,_,_,getter,fresh,room,free,rfl⟩
  · rintro ⟨base,p,d,getter,fresh,room,free,rfl⟩
    have first : Runs δ (base.set o (blank p true none)) (createSharedByteDataBlock n)
        (initialized (base.set o (blank p true none)) d n) (.ok (.shared d n)) := by
      rw [create_shared,ite_eq_left room]
      exact ⟨d,free,rfl,rfl⟩
    have before : (initialized (base.set o (blank p true none)) d n).objects o =
        some (blank p true none) := Heap.get_set _ _ _
    apply Runs.bind_normal (Instances.constructor_iff.mpr ⟨_,_,getter,fresh,rfl⟩)
    apply Runs.bind_normal first
    apply Runs.bind_normal ((assign_iff _).mpr ⟨_,before,rfl,rfl⟩)
    exact Runs.bind_normal ((assign_iff _).mpr ⟨_,Heap.get_set _ _ _,rfl,rfl⟩) .done

/-- Growth-capable allocation under the runtime's direct length-block
store interpretation. The literal SetValueInBuffer call in the draft
instead has no well-typed normal run (Allocation.strict_no_normal). -/
theorem growable_iff :
    Runs δ h (allocateSharedArrayBuffer r nt n (some cap)) final (.ok o) ↔
    n ≤ cap ∧ ∃ base p d i, Runs δ h (getPrototypeFromConstructor r nt Realm.sharedArrayBufferProto)
      base (.ok p) ∧ base.objects o = none ∧
      δ.host.canAllocate (base.set o (Allocation.blank p)) cap true = true ∧
      base.sharedBlocks d = none ∧
      δ.host.canAllocate (Allocation.reserved base o p d cap) 8 true = true ∧
      base.sharedBlocks i = none ∧ i ≠ d ∧ final = Allocation.ready δ base o p d cap i n := by
  constructor
  · intro run
    rw [Allocation.implementation] at run
    unfold Allocation.growable at run
    split at run
    · cases run
    rename_i fits
    obtain ⟨_,obj,made,tail⟩ := split run
    obtain ⟨base,p,getter,fresh,rfl⟩ := Instances.constructor_iff.mp made
    obtain ⟨_,_,first,tail⟩ := split tail
    have yes := (create_shared _).mp first
    split at yes
    case isFalse => cases yes.2
    rename_i room
    obtain ⟨d,free,rfl,eq⟩ := yes
    cases eq
    obtain ⟨_,_,init,tail⟩ := split tail
    obtain ⟨cell,seen,rfl,_⟩ := (assign_iff _).mp init
    have same := Option.some.inj ((Heap.get_set base obj (Allocation.blank p)).symm.trans seen)
    subst cell
    obtain ⟨_,_,second,tail⟩ := split tail
    have yes := (create_shared _).mp second
    split at yes
    case isFalse => cases yes.2
    rename_i space
    obtain ⟨i,unused,rfl,eq⟩ := yes
    cases eq
    change (initialized (base.set obj (Allocation.blank p)) d cap).sharedBlocks i = none at unused
    have ne : i ≠ d := by rintro rfl; rw [fresh_id] at unused; contradiction
    rw [old_id _ _ _ _ ne] at unused
    obtain ⟨_,_,store,tail⟩ := split tail
    obtain ⟨rfl,_⟩ := Allocation.direct_iff.mp store
    obtain ⟨_,_,init,tail⟩ := split tail
    obtain ⟨cell,seen,rfl,_⟩ := (assign_iff _).mp init
    have same := Option.some.inj ((Heap.get_set (initialized (base.set obj (Allocation.blank p))
      d cap) obj (Allocation.staged p d cap)).symm.trans seen)
    subst cell
    cases tail
    exact ⟨Nat.le_of_not_gt fits,_,_,_,_,getter,fresh,room,free,space,unused,ne,rfl⟩
  · rintro ⟨fits,base,p,d,i,getter,fresh,room,free,space,unused,ne,rfl⟩
    exact Allocation.success fits getter fresh room free space unused ne

theorem shared_refused
    (getter : Runs δ h (getPrototypeFromConstructor r nt Realm.sharedArrayBufferProto) base (.ok p))
    (fresh : base.objects o = none) (fits : ∀ k, limit = some k → n ≤ k)
    (no : δ.host.canAllocate (base.set o (blank p true limit)) (limit.getD n) true = false) :
    Runs δ h (allocateSharedArrayBuffer r nt n limit)
      (base.set o (blank p true limit)) (.error (.fault .rangeError)) := by
  have bound : limit.any (n > ·) = false := by
    cases limit with
    | none => rfl
    | some k => simp [show ¬ n > k from Nat.not_lt.mpr (fits k rfl)]
  unfold allocateSharedArrayBuffer
  rw [bound,ite_eq_right (by decide)]
  have first : Runs δ (base.set o (blank p true limit)) (createSharedByteDataBlock (limit.getD n))
      (base.set o (blank p true limit)) (.error (.fault .rangeError)) := by
    rw [create_shared,no,ite_eq_right (by decide)]
    exact ⟨rfl,rfl⟩
  apply Runs.bind_normal (Instances.constructor_iff.mpr ⟨_,_,getter,fresh,rfl⟩)
  exact first.bind_abrupt

theorem fixed_at (h : Heap) (o p : ObjectId) (d n : Nat) :
    (fixedReady h o p d n).objects o =
      some (filled p {data := some (.shared d n),byteLength := n}) := Heap.get_set _ _ _

theorem growable_at (δ : Dispatch) (h : Heap) (o p : ObjectId) (d cap i n : Nat) :
    (Allocation.ready δ h o p d cap i n).objects o =
      some (filled p {data := some (.shared d cap),byteLengthBlock := some (.shared i 8), maxByteLength := some cap}) := Heap.get_set _ _ _

end Ecma262.Runtime.BufferConstructors
