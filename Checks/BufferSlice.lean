import Ecma262.Runtime.BufferSlice

namespace Ecma262.Runtime.BufferSlice.Checks
open Memory DataBlocks ReferenceRecords Sharing
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2200

variable {h z : Heap} {r : Realm} {o fn target : ObjectId} {c q : Cell}
  {isShared : Bool} {src dst : BufferSlots} {act : Program ObjectId}
  {n first : Nat}

/-- Only the host Get/Construct operations are supplied by this fixture.
Both property reads select the specified constructor. Its action can
mutate the source before returning an existing destination. -/
def fixture (fn : ObjectId) (act : Program ObjectId) : Dispatch where
  body := fun _ _ _ method => match method with
    | .get .. => some (.done (.object fn))
    | .construct .. => some act
    | _ => none

theorem create_by (found : h.objects o = some c)
    (ctor : h.objects fn = some q) (yes : q.constructor = true)
    (made : Runs (fixture fn act) h act z (.ok target)) :
    create (fixture fn act) r isShared o n h z (.ok target) := by
  refine .inl ⟨h,fn,?_,⟨_,_,ctor,rfl,made⟩⟩
  rw [← PromiseAudit.run_species]
  exact PromiseAudit.selected (.step (.invoke found (body := .done (.object fn)) rfl .done) .done)
    (.step (.invoke ctor (body := .done (.object fn)) rfl .done) .done) ⟨_,ctor,yes⟩

def original : BufferSlots := {
  data := some (.localBytes [10,11,12,13]),byteLength := 4,
  maxByteLength := some 8}

def prior : BufferSlots := {data := some (.localBytes [6,7,8,9]),byteLength := 4}

def shrink (r : Realm) (o target : ObjectId) : Program ObjectId := do
  let _ ← resizeArrayBuffer r (.object o) (ArrayFn.number 2)
  return target

/-- The constructor observes a request for three bytes. After it shrinks
the source to two, only the byte at index one is copied. The remaining
three bytes of its four-byte result retain their original values. -/
theorem shrinking (r : Realm) (found : h.objects o = some c) (slot : c.buffer = some original)
    (ctor : h.objects fn = some q) (yes : q.constructor = true)
    (live : h.objects target = some d) (buffer : d.buffer = some prior) (diff : target ≠ o) :
    let mid := BufferConstructors.Resize.store h o c original [10,11,12,13] 2
    Runs (fixture fn (shrink r o target)) h (arrayBufferMethod r (.slice false) (.object o)
      [ArrayFn.number 1]) (store mid target d prior [11,7,8,9]) (.ok (.object target)) := by
  intro mid
  let δ := fixture fn (shrink r o target)
  have resize : Runs δ h (resizeArrayBuffer r (.object o) (ArrayFn.number 2)) mid (.ok .undefined) :=
    (BufferConstructors.Resize.standard_iff (δ := δ) found slot (xs := [10,11,12,13]) rfl rfl
      (cap := 8) rfl (n := 2) (by decide) rfl).mpr ⟨rfl,rfl⟩
  have action : Runs δ h (shrink r o target) mid (.ok target) := Runs.bind_normal resize .done
  change Runs δ h (sliceArrayBuffer r false (.object o) (ArrayFn.number 1) .undefined) _ _
  rw [local_begin found slot rfl,ite_eq_right (by decide)]
  apply selected (absolute _ r h (n := 4) (i := 1) (by decide) (by decide))
    (show ArrayMoves.finishAt δ r .undefined 4 h h (.ok 4) from ⟨rfl,rfl⟩)
    (create_by found ctor yes action)
  have kept : mid.objects target = some d := (Heap.get_other _ _ _ _ diff).trans live
  apply (local_after (Heap.get_set ..) (src := BufferConstructors.Resize.updated original
    [10,11,12,13] 2) rfl (xs := [10,11]) rfl rfl kept buffer (ys := [6,7,8,9]) rfl rfl diff
    (by decide)).mpr
  exact ⟨rfl,rfl⟩

def detaching (o target : ObjectId) : Program ObjectId := do
  detachArrayBuffer o
  return target

theorem detached (r : Realm) (found : h.objects o = some c) (slot : c.buffer = some original)
    (ctor : h.objects fn = some q) (yes : q.constructor = true)
    (live : h.objects target = some d) (buffer : d.buffer = some prior) (diff : target ≠ o) :
    let mid := h.set o {c with buffer := some (detachedSlots original)}
    Runs (fixture fn (detaching o target)) h (arrayBufferMethod r (.slice false) (.object o) [])
      mid (.error (.fault .typeError)) := by
  intro mid
  let δ := fixture fn (detaching o target)
  have detach : Runs δ h (detachArrayBuffer o) mid (.ok ()) :=
    (BufferConstructors.detach_iff found slot rfl none).mpr ⟨rfl,rfl⟩
  have action : Runs δ h (detaching o target) mid (.ok target) := Runs.bind_normal detach .done
  change Runs δ h (sliceArrayBuffer r false (.object o) .undefined .undefined) _ _
  rw [local_begin found slot rfl,ite_eq_right (by decide)]
  have start : ArrayMoves.clamped δ r .undefined 4 h h (.ok 0) := by
    rw [← ArrayMoves.run_clamped]
    exact Runs.done
  apply selected start (show ArrayMoves.finishAt δ r .undefined 4 h h (.ok 4) from ⟨rfl,rfl⟩)
    (create_by found ctor yes action)
  have kept : mid.objects target = some d := (Heap.get_other _ _ _ _ diff).trans live
  have gone : mid.objects o = some {c with buffer := some (detachedSlots original)} :=
    Heap.get_set ..
  rw [post_detach gone (src := detachedSlots original) rfl rfl kept buffer rfl]
  exact ⟨rfl,rfl⟩

variable {left right : Payload} {i j : Nat}

/-- Distinct wrappers of one shared data block are rejected before
reading the length block of the growable destination. -/
theorem alias (r : Realm) (source : left.Available h o) (fixed : left.lengthBlock = none)
    (dest : right.Available h target) (same : left.data = right.data)
    (ctor : h.objects fn = some q) (yes : q.constructor = true) :
    Runs (fixture fn (.done target)) h (arrayBufferMethod r (.slice true) (.object o) [])
      h (.error (.fault .typeError)) := by
  let δ := fixture fn (.done target)
  change Runs δ h (sliceArrayBuffer r true (.object o) .undefined .undefined) _ _
  rw [shared_begin source]
  have start : ArrayMoves.clamped δ r .undefined left.capacity h h (.ok 0) := by
    have cvt : toIntegerOrInfinity r.options .undefined = .done (.finite 0) := rfl
    simp only [ArrayMoves.clamped,cvt,OperatorsAudit.coercion,followed_success]
    rw [show ArrayMoves.clamp left.capacity (.finite 0) = 0 by simp [ArrayMoves.clamp]]
    exact ⟨rfl,rfl⟩
  obtain ⟨_,found,_⟩ := source.2
  refine ⟨h,left.capacity,by rw [length,fixed]; exact ⟨rfl,rfl⟩,?_⟩
  apply selected start (show ArrayMoves.finishAt δ r .undefined left.capacity h h
      (.ok left.capacity) from ⟨rfl,rfl⟩)
    (create_by found ctor yes (act := .done target) Runs.done)
  rw [same_block dest same]
  exact ⟨rfl,rfl⟩

def observed (δ : Dispatch) (i n : Nat) :=
  lengthRead i .sc (encodeLength n δ.host.agent.littleEndian)

theorem length_event (δ : Dispatch) (h : Heap) (live : left.lengthBlock = some i)
    (small : n < 2^64) : length δ left h (emit h [observed δ i n]) n := by
  rw [length,live]
  have sz : (encodeLength n δ.host.agent.littleEndian).length = 8 := by
    rw [Sharing.encode _ small,Buffer.endian_length,Buffer.pack_size]
  refine ⟨_,sz,rfl,?_⟩
  have eq := Sharing.roundtrip δ.host.agent.littleEndian small
  rw [Sharing.decode _ _ sz] at eq
  have inj (x y : Nat) (e : Program.done x = Program.done y) : x = y := by cases e; rfl
  exact (inj _ _ eq).symm

/-- A short growable target fails after both sequentially consistent
length reads. No byte reads or writes have happened on this path. -/
theorem short_target (r : Realm) (source : left.Available h o) (grown : left.lengthBlock = some i)
    (dest : right.Available h target) (growing : right.lengthBlock = some j)
    (separate : left.data ≠ right.data)
    (fits : 4 ≤ left.capacity) (room : 4 ≤ right.capacity)
    (ctor : h.objects fn = some q) (yes : q.constructor = true) :
    let δ := fixture fn (.done target)
    Runs δ h (arrayBufferMethod r (.slice true) (.object o) [])
      (emit h [observed δ i 4,observed δ j 3]) (.error (.fault .typeError)) := by
  intro δ
  let mid := emit h [observed δ i 4]
  change Runs δ h (sliceArrayBuffer r true (.object o) .undefined .undefined) _ _
  rw [shared_begin source]
  refine ⟨mid,4,length_event δ h grown (by decide),?_⟩
  obtain ⟨c,found,_⟩ := source.2
  have here : mid.objects o = some c := found
  have present : mid.objects fn = some q := ctor
  have start : ArrayMoves.clamped δ r .undefined 4 mid mid (.ok 0) := by
    rw [← ArrayMoves.run_clamped]
    exact Runs.done
  apply selected start (show ArrayMoves.finishAt δ r .undefined 4 mid mid (.ok 4) from ⟨rfl,rfl⟩)
    (create_by here present yes (act := .done target) Runs.done)
  have still : right.Available mid target := dest
  have read := length_event δ mid growing (n := 3) (by decide)
  apply (shared_after still (count := 4) (first := 0) separate fits room).mpr
  refine ⟨_,_,read,?_⟩
  rw [ite_eq_left (by decide : 3 < (4 : Nat))]
  exact ⟨(emit_add h [observed δ i 4] [observed δ j 3]).symm,rfl⟩

end Ecma262.Runtime.BufferSlice.Checks
