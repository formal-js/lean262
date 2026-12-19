module

public import Ecma262.Runtime.TypedSet.Public
public import Ecma262.Runtime.DataBlocks

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedSet
open ReferenceRecords Memory
open DataBlocks (zeros emit slice readEvents)
open BufferConstructors (localSlots ready filled Limits)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {δ : Dispatch} {r initial : Realm} {h f : Heap} {src tmp : ObjectId} {a n : Nat}
    {b : BufferSlots} {c : Cell} {block : DataBlock} {p : ObjectId} {xs : Bytes}

/-- CloneArrayBuffer snapshots a local subrange without a memory event.
Shared source bytes are separate unordered, no-tear reads in increasing
order. The supplied candidate execution determines their payload. -/
def Snapshot (block : DataBlock) (a n : Nat) (bytes : Bytes) (events : List MemoryEntry) : Prop :=
  bytes.length = n ∧ match block with
  | .packed old => bytes = old.slice a n ∧ events = []
  | .shared id _ => events = readEvents id a (List.range n) bytes

private theorem entire (len : xs.length = n) : replaceBytes (zeros n) 0 xs = xs := by
  simp [replaceBytes,zeros,len]

theorem snapshot_iff (inside : a+n ≤ block.size) {out : Outcome DataBlock} :
    Runs δ h (copyDataBlockBytes (.localBytes (zeros n)) 0 block a n) f out ↔
      ∃ bytes events, Snapshot block a n bytes events ∧ f = emit h events ∧
        out = .ok (.localBytes bytes) := by
  have room : 0+n ≤ (zeros n).length := by simp [zeros]
  cases block with
  | packed block =>
    obtain ⟨old,rfl⟩ := LocalBytes.represented block
    have len := DataBlocks.slice_length (xs := old) inside
    change Runs δ h (copyDataBlockBytes (.localBytes (zeros n)) 0 (.localBytes old) a n) f out ↔ _
    rw [DataBlocks.local_copy (xs := old) inside room,entire len]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨_,[],⟨len,rfl,rfl⟩,(DataBlocks.emit_nil _).symm,rfl⟩
    · rintro ⟨bytes,events,⟨_,eq,none⟩,rfl,rfl⟩
      change bytes = slice old a n at eq
      subst bytes events
      exact ⟨DataBlocks.emit_nil _,rfl⟩
  | shared id cap =>
    change a+n ≤ cap at inside
    rw [DataBlocks.from_shared inside room]
    constructor
    · rintro ⟨bytes,len,rfl,rfl⟩
      exact ⟨bytes,_,⟨len,rfl⟩,rfl,by rw [entire len]⟩
    · rintro ⟨bytes,events,⟨len,eq⟩,rfl,rfl⟩
      exact ⟨bytes,len,by rw [eq],by rw [entire len]⟩

def snapshotCell (p : ObjectId) (n : Nat) (bytes : Bytes) : Cell :=
  filled p {(localSlots n none) with data := some (.localBytes bytes)}

theorem into_iff (inside : a+n ≤ block.size)
    (target : h.objects tmp = some (filled p (localSlots n none))) :
    Runs δ h (copyIntoBuffer tmp block a n) f (.ok ()) ↔
      ∃ bytes events, Snapshot block a n bytes events ∧
        f = (emit h events).set tmp (snapshotCell p n bytes) := by
  unfold copyIntoBuffer
  simp only [Bind.bind]
  rw [BufferConstructors.read_slots target (b := localSlots n none) rfl,EnvironmentRecords.required_iff]
  constructor
  · rintro ⟨data,eq,more⟩
    change some (DataBlock.localBytes (zeros n)) = some data at eq
    cases eq
    obtain ⟨mid,raw,copied,done⟩ := CollectionKeys.normal more
    obtain ⟨bytes,events,ok,rfl,eq⟩ := (snapshot_iff inside).mp copied
    cases eq
    change run δ (setBufferSlots tmp
      {(localSlots n none) with data := some (.localBytes bytes)}) (emit h events) f (.ok ()) at done
    simp only [setBufferSlots,Bind.bind,run_bind,run_read,run_write,followed_ok] at done
    obtain ⟨_,cell,⟨_,found,rfl,eq⟩,_,result,_⟩ := done
    cases eq
    cases target.symm.trans found
    exact ⟨bytes,events,ok,result⟩
  · rintro ⟨bytes,events,ok,rfl⟩
    refine ⟨_,rfl,?_⟩
    apply Runs.bind_normal ((snapshot_iff inside).mpr ⟨bytes,events,ok,rfl,rfl⟩)
    have still : (emit h events).objects tmp = some (filled p (localSlots n none)) := target
    exact .step (.read still) (.step (.write still) .done)

/-- All normal clone outcomes, including allocation, its prototype lookup
and any events caused by a shared source. -/
theorem clone_iff (source : h.objects src = some c) (slots : c.buffer = some b)
    (data : b.data = some block) (inside : a+n ≤ block.size) :
    Runs δ h (cloneArrayBuffer r src a n) f (.ok tmp) ↔
      ∃ base proto bytes events,
        Runs δ h (getPrototypeFromConstructor r r.arrayBufferConstructor Realm.arrayBufferProto)
          base (.ok proto) ∧ base.objects tmp = none ∧ Limits δ base tmp proto n none ∧
        Snapshot block a n bytes events ∧
        f = (emit (ready base tmp proto n none) events).set tmp (snapshotCell proto n bytes) := by
  unfold cloneArrayBuffer
  simp only [Bind.bind]
  rw [BufferConstructors.read_slots source slots]
  have attached : b.detached = false := by simp [BufferSlots.detached,data]
  rw [attached,ite_eq_right (by decide)]
  constructor
  · intro run
    obtain ⟨_,obj,made,rest⟩ := CollectionKeys.normal run
    obtain ⟨base,proto,getter,fresh,allowed,rfl⟩ := BufferConstructors.local_iff.mp made
    rw [EnvironmentRecords.required_iff,data] at rest
    obtain ⟨_,eq,tail⟩ := rest
    cases eq
    obtain ⟨_,_,copy,done⟩ := CollectionKeys.normal tail
    cases done
    obtain ⟨bytes,events,snap,result⟩ := (into_iff inside (BufferConstructors.ready_at _ _ _ _ _)).mp copy
    exact ⟨base,proto,bytes,events,getter,fresh,allowed,snap,result⟩
  · rintro ⟨base,proto,bytes,events,getter,fresh,allowed,snap,rfl⟩
    apply Runs.bind_normal (BufferConstructors.local_iff.mpr ⟨_,_,getter,fresh,allowed,rfl⟩)
    apply EnvironmentRecords.required_iff.mpr
    exact ⟨_,data,Runs.bind_normal ((into_iff inside (BufferConstructors.ready_at _ _ _ _ _)).mpr
      ⟨bytes,events,snap,rfl⟩) .done⟩

end Ecma262.Runtime.TypedSet
