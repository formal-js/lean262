module

public import Ecma262.Runtime.Sharing.Allocation
public import Ecma262.Runtime.Instances

@[expose] public section

namespace Ecma262.Runtime.Sharing.Allocation
open Memory Buffer DataBlocks

def blank (proto : ObjectId) :=
  ordinaryWithSlots (some proto) (bufferSlotNames true true)

def staged (proto : ObjectId) (d cap : Nat) :=
  {(blank proto).initializeSlots ["ArrayBufferData"] with buffer := some {data := some (.shared d cap)}}

def reserved (h : Heap) (o proto : ObjectId) (d cap : Nat) :=
  (initialized (h.set o (blank proto)) d cap).set o (staged proto d cap)

def ready (δ : Dispatch) (h : Heap) (o proto : ObjectId) (d cap i n : Nat) :=
  let both := initialized (reserved h o proto d cap) i 8
  assign (emit both [entry δ i n]) o (staged proto d cap)
    {data := some (.shared d cap),byteLengthBlock := some (.shared i 8),maxByteLength := some cap}
    ["ArrayBufferByteLengthData","ArrayBufferMaxByteLength"]

variable {δ : Dispatch} {h base : Heap} {o proto ctor : ObjectId} {n cap i d : Nat}
  {realm : Realm} {store : Argument → Nat → Program Unit}

theorem placed (fits : n ≤ cap)
    (getter : Runs δ h (getPrototypeFromConstructor realm ctor Realm.sharedArrayBufferProto)
      base (.ok proto))
    (fresh : base.objects o = none)
    (space : δ.host.canAllocate (base.set o (blank proto)) cap true = true)
    (data : base.sharedBlocks d = none)
    {after : Heap} {out : Outcome ObjectId}
    (resumeProof : Runs δ (reserved base o proto d cap) (do
      let lengthBlock ← createSharedByteDataBlock 8
      store (.inr lengthBlock) n
      initializeBuffer o {data := some (.shared d cap),byteLengthBlock := some lengthBlock,
                          maxByteLength := some cap} ["ArrayBufferByteLengthData","ArrayBufferMaxByteLength"]
      return o) after out) :
    Runs δ h (growable store realm ctor n cap) after out := by
  unfold growable
  rw [ite_eq_right (Nat.not_lt.mpr fits)]
  have construct : Runs δ h (ordinaryCreateFromConstructor realm ctor Realm.sharedArrayBufferProto
      (bufferSlotNames true true)) (base.set o (blank proto)) (.ok o) :=
    Instances.constructor_iff.mpr ⟨_,_,getter,fresh,rfl⟩
  have block : Runs δ (base.set o (blank proto)) (createSharedByteDataBlock cap)
      (initialized (base.set o (blank proto)) d cap) (.ok (.shared d cap)) := by
    rw [create_shared,ite_eq_left space]
    exact ⟨d,data,rfl,rfl⟩
  refine construct.bind_normal (block.bind_normal ?_)
  have first : Runs δ (initialized (base.set o (blank proto)) d cap)
      (initializeBuffer o {data := some (.shared d cap)} ["ArrayBufferData"])
      (reserved base o proto d cap) (.ok ()) :=
    (assign_iff _).mpr ⟨blank proto,Heap.get_set _ _ _,rfl,rfl⟩
  exact first.bind_normal resumeProof

theorem second_failure (fits : n ≤ cap)
    (getter : Runs δ h (getPrototypeFromConstructor realm ctor Realm.sharedArrayBufferProto)
      base (.ok proto)) (fresh : base.objects o = none)
    (space : δ.host.canAllocate (base.set o (blank proto)) cap true = true)
    (data : base.sharedBlocks d = none)
    (no : δ.host.canAllocate (reserved base o proto d cap) 8 true = false) :
    Runs δ h (growable store realm ctor n cap) (reserved base o proto d cap)
      (.error (.fault .rangeError)) := by
  apply placed fits getter fresh space data
  have failed : Runs δ (reserved base o proto d cap) (createSharedByteDataBlock 8)
      (reserved base o proto d cap) (.error (.fault .rangeError)) := by
    rw [create_shared,no,ite_eq_right (by decide)]
    exact ⟨rfl,rfl⟩
  exact failed.bind_abrupt

theorem success (fits : n ≤ cap)
    (getter : Runs δ h (getPrototypeFromConstructor realm ctor Realm.sharedArrayBufferProto)
      base (.ok proto)) (fresh : base.objects o = none)
    (space : δ.host.canAllocate (base.set o (blank proto)) cap true = true)
    (data : base.sharedBlocks d = none)
    (yes : δ.host.canAllocate (reserved base o proto d cap) 8 true = true)
    (freeLength : base.sharedBlocks i = none) (separate : i ≠ d) :
    Runs δ h (allocateSharedArrayBuffer realm ctor n (some cap))
      (ready δ base o proto d cap i n) (.ok o) := by
  rw [implementation]
  apply placed fits getter fresh space data
  let both := initialized (reserved base o proto d cap) i 8
  have block : Runs δ (reserved base o proto d cap) (createSharedByteDataBlock 8)
      both (.ok (.shared i 8)) := by
    rw [create_shared,ite_eq_left yes]
    exact ⟨i,(old_id _ d cap i separate).trans freeLength,rfl,rfl⟩
  have set : Runs δ both (direct (.inr (.shared i 8)) n) (emit both [entry δ i n]) (.ok ()) :=
    direct_iff.mpr ⟨rfl,rfl⟩
  refine block.bind_normal (set.bind_normal ?_)
  have before : (emit both [entry δ i n]).objects o = some (staged proto d cap) :=
    Heap.get_set _ _ _
  exact Runs.bind_normal ((assign_iff _).mpr ⟨_,before,rfl,rfl⟩) .done

end Ecma262.Runtime.Sharing.Allocation
