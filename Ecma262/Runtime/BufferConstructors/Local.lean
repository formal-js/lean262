module

public import Ecma262.Runtime.Sharing.Construction

@[expose] public section

namespace Ecma262.Runtime.BufferConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open DataBlocks
open Sharing.Allocation (assign_iff split)
variable {δ : Dispatch} {r : Realm} {h mid base final : Heap} {o p nt : ObjectId}
  {c : Cell} {b : BufferSlots} {n cap i d : Nat} {limit : Option Nat}

def blank (p : ObjectId) (shared : Bool) (limit : Option Nat) :=
  ordinaryWithSlots (some p) (bufferSlotNames shared limit.isSome)

def localSlots (n : Nat) (limit : Option Nat) : BufferSlots :=
  {data := some (.localBytes (zeros n)),byteLength := n,maxByteLength := limit}

def filled (p : ObjectId) (slots : BufferSlots) : Cell :=
  {base := Ordinary.create (some p),buffer := some slots}

theorem fields (p : ObjectId) (b : BufferSlots) :
    Instances.FreshOrdinary (filled p b) p ∧
    (filled p b).undefinedSlots = [] ∧ (filled p b).hasInternalSlot .ArrayBufferData = true ∧
    (filled p b).hasInternalSlot .ArrayBufferMaxByteLength = b.maxByteLength.isSome := by
  refine ⟨Instances.skeleton p [],rfl,rfl,?_⟩
  simp [filled,Cell.hasInternalSlot,Cell.typedSlot]

theorem local_fields (n : Nat) (limit : Option Nat) :
    let b := localSlots n limit
    b.isShared = false ∧ b.detached = false ∧ b.fixed = limit.isNone ∧
    b.data = some (.localBytes (zeros n)) ∧ b.byteLength = n ∧ b.maxByteLength = limit ∧
    b.detachKey = none ∧ b.byteLengthBlock = none ∧ (∀ i < n, (zeros n)[i]? = some 0) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ inside => zero_iff.mpr ⟨inside,rfl⟩⟩

def staging (p : ObjectId) (n : Nat) (limit : Option Nat) :=
  {(blank p false limit).initializeSlots (bufferSlotNames false false) with
    buffer := some (localSlots n none)}

def staged (h : Heap) (o p : ObjectId) (n : Nat) (limit : Option Nat) :=
  (h.set o (blank p false limit)).set o (staging p n limit)

def ready (h : Heap) (o p : ObjectId) (n : Nat) (limit : Option Nat) :=
  let s := staged h o p n limit
  if limit.isSome then s.set o (filled p (localSlots n limit)) else s

theorem ready_at (h : Heap) (o p : ObjectId) (n : Nat) (limit : Option Nat) :
    (ready h o p n limit).objects o = some (filled p (localSlots n limit)) := by
  cases limit <;> exact Heap.get_set _ _ _

theorem reserve_iff (shared : Bool) :
    Runs δ h (reserveBytes n shared) final out ↔
      final = h ∧ out = if δ.host.canAllocate h n shared then .ok () else .error (.fault .rangeError) := by
  constructor
  · intro run
    cases run with
    | step check tail =>
      obtain ⟨rfl,rfl⟩ := DataBlocks.evidence check
      cases yes : δ.host.canAllocate _ n shared <;> rw [yes] at tail <;> cases tail <;> exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    refine .step .canAllocate ?_
    cases yes : δ.host.canAllocate _ n shared <;> exact .done

def Limits (δ : Dispatch) (h : Heap) (o p : ObjectId) (n : Nat) (limit : Option Nat) : Prop :=
  n < 2^53 ∧ δ.host.canAllocate (h.set o (blank p false limit)) n false = true ∧
    ∀ cap, limit = some cap → n ≤ cap ∧
      δ.host.canAllocate (staged h o p n limit) cap false = true

theorem local_success
    (getter : Runs δ h (getPrototypeFromConstructor r nt Realm.arrayBufferProto) base (.ok p))
    (fresh : base.objects o = none) (yes : Limits δ base o p n limit) :
    Runs δ h (allocateArrayBuffer r nt n limit) (ready base o p n limit) (.ok o) := by
  have bound : limit.any (n > ·) = false := by
    cases limit with
    | none => rfl
    | some k => simp [show ¬ n > k from Nat.not_lt.mpr (yes.2.2 k rfl).1]
  have obj : Runs δ h (ordinaryCreateFromConstructor r nt Realm.arrayBufferProto
      (bufferSlotNames false limit.isSome)) (base.set o (blank p false limit)) (.ok o) :=
    Instances.constructor_iff.mpr ⟨_,_,getter,fresh,rfl⟩
  have block : Runs δ (base.set o (blank p false limit)) (createByteDataBlock n)
      (base.set o (blank p false limit)) (.ok (.localBytes (zeros n))) :=
    (create n).mpr ⟨rfl,(ite_eq_left ⟨yes.1,yes.2.1⟩).symm⟩
  have first : Runs δ (base.set o (blank p false limit))
      (initializeBuffer o (localSlots n none) (bufferSlotNames false false))
      (staged base o p n limit) (.ok ()) :=
    (assign_iff _).mpr ⟨_,Heap.get_set _ _ _,rfl,rfl⟩
  unfold allocateArrayBuffer
  rw [bound,ite_eq_right (by decide)]
  apply Runs.bind_normal obj
  apply Runs.bind_normal block
  apply Runs.bind_normal first
  cases limit with
  | none => exact .done
  | some k =>
    have second : Runs δ (staged base o p n (some k)) (reserveBytes k false)
        (staged base o p n (some k)) (.ok ()) :=
      (reserve_iff _).mpr ⟨rfl,(ite_eq_left (yes.2.2 _ rfl).2).symm⟩
    apply Runs.bind_normal second
    exact Runs.bind_normal ((assign_iff _).mpr ⟨_,Heap.get_set _ _ _,rfl,rfl⟩) .done

/-- Complete normal outcomes, including arbitrary prototype lookup
effects, an unused identity, and the two separate allocation decisions. -/
theorem local_iff :
    Runs δ h (allocateArrayBuffer r nt n limit) final (.ok o) ↔
    ∃ base p, Runs δ h (getPrototypeFromConstructor r nt Realm.arrayBufferProto) base (.ok p) ∧
      base.objects o = none ∧ Limits δ base o p n limit ∧ final = ready base o p n limit := by
  constructor
  · intro run
    unfold allocateArrayBuffer at run
    split at run
    · cases run
    rename_i fits
    obtain ⟨_,obj,made,tail⟩ := split run
    obtain ⟨base,p,getter,fresh,rfl⟩ := Instances.constructor_iff.mp made
    obtain ⟨_,_,first,tail⟩ := split tail
    obtain ⟨rfl,eq⟩ := (create _).mp first
    split at eq <;> try contradiction
    rename_i room
    cases eq
    obtain ⟨_,_,init,tail⟩ := split tail
    obtain ⟨cell,seen,rfl,_⟩ := (assign_iff _).mp init
    rw [Heap.get_set] at seen
    cases seen
    cases limit with
    | none =>
      cases tail
      exact ⟨_,_,getter,fresh,⟨room.1,room.2,by intros; contradiction⟩,rfl⟩
    | some k =>
      obtain ⟨_,_,check,tail⟩ := split tail
      obtain ⟨rfl,eq⟩ := (reserve_iff _).mp check
      split at eq <;> try contradiction
      rename_i second
      obtain ⟨_,_,init,tail⟩ := split tail
      obtain ⟨_,seen,rfl,_⟩ := (assign_iff _).mp init
      rw [Sharing.Allocation.assign,Heap.get_set] at seen
      cases seen
      cases tail
      simp at fits
      exact ⟨_,_,getter,fresh,⟨room.1,room.2,fun _ e => by cases e; exact ⟨fits,second⟩⟩,rfl⟩
  · rintro ⟨_,_,getter,fresh,yes,rfl⟩
    exact local_success getter fresh yes

theorem local_refused
    (getter : Runs δ h (getPrototypeFromConstructor r nt Realm.arrayBufferProto) base (.ok p))
    (fresh : base.objects o = none) (fits : ∀ k, limit = some k → n ≤ k)
    (no : ¬(n < 2^53 ∧ δ.host.canAllocate (base.set o (blank p false limit)) n false = true)) :
    Runs δ h (allocateArrayBuffer r nt n limit)
      (base.set o (blank p false limit)) (.error (.fault .rangeError)) := by
  have bound : limit.any (n > ·) = false := by
    cases limit with
    | none => rfl
    | some k => simp [show ¬ n > k from Nat.not_lt.mpr (fits k rfl)]
  unfold allocateArrayBuffer
  rw [bound,ite_eq_right (by decide)]
  have first : Runs δ (base.set o (blank p false limit)) (createByteDataBlock n)
      (base.set o (blank p false limit)) (.error (.fault .rangeError)) :=
    (create n).mpr ⟨rfl,(ite_eq_right no).symm⟩
  apply Runs.bind_normal (Instances.constructor_iff.mpr ⟨_,_,getter,fresh,rfl⟩)
  exact first.bind_abrupt

theorem reserve_refused
    (getter : Runs δ h (getPrototypeFromConstructor r nt Realm.arrayBufferProto) base (.ok p))
    (fresh : base.objects o = none) (fits : n ≤ cap) (small : n < 2^53)
    (yes : δ.host.canAllocate (base.set o (blank p false (some cap))) n false = true)
    (no : δ.host.canAllocate (staged base o p n (some cap)) cap false = false) :
    Runs δ h (allocateArrayBuffer r nt n (some cap)) (staged base o p n (some cap))
      (.error (.fault .rangeError)) := by
  have bound : (some cap).any (n > ·) = false := by simp [show ¬ n > cap from Nat.not_lt.mpr fits]
  have first : Runs δ (base.set o (blank p false (some cap))) (createByteDataBlock n)
      (base.set o (blank p false (some cap))) (.ok (.localBytes (zeros n))) :=
    (create n).mpr ⟨rfl,(ite_eq_left ⟨small,yes⟩).symm⟩
  have last : Runs δ (staged base o p n (some cap)) (reserveBytes cap false)
      (staged base o p n (some cap)) (.error (.fault .rangeError)) :=
    (reserve_iff _).mpr ⟨rfl,(ite_eq_right (by simp [no])).symm⟩
  unfold allocateArrayBuffer
  rw [bound,ite_eq_right (by decide)]
  apply Runs.bind_normal (Instances.constructor_iff.mpr ⟨_,_,getter,fresh,rfl⟩)
  apply Runs.bind_normal first
  apply Runs.bind_normal ((assign_iff _).mpr ⟨_,Heap.get_set _ _ _,rfl,rfl⟩)
  exact last.bind_abrupt

end Ecma262.Runtime.BufferConstructors
