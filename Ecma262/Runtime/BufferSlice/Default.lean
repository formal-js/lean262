module

public import Ecma262.Runtime.BufferSlice.Species

@[expose] public section

namespace Ecma262.Runtime.BufferSlice
open Memory DataBlocks Sharing BufferConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {r : Realm} {h : Heap} {o target : ObjectId} {b : BufferSlots}
  {access : SharedAccess} {first last n id : Nat} {xs : Bytes} {msg : Payload}

def instanceBytes (r : Realm) (xs : Bytes) :=
  filled r.arrayBufferProto {data := some (.localBytes xs),byteLength := xs.length}

theorem local_lookup (room : n ≤ ys.length) (dest : h.objects target = some d)
    (shape : d = filled r.arrayBufferProto {data := some (.localBytes ys),byteLength := n})
    (eq : ys.length = n) :
    (localResult h target d {data := some (.localBytes ys),byteLength := n}
      xs ys first n).objects target = some (instanceBytes r (payload xs ys first n)) := by
  subst n
  subst d
  unfold localResult
  split
  · rw [store,Heap.get_set,instanceBytes,payload_length room]
    rfl
  · rename_i off
    have no : payload xs ys first ys.length = ys := by
      simp [payload,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt off),replaceBytes,slice]
    rw [no,instanceBytes,dest]

/-- End-to-end execution for a local fixed or resizable source with the
inherited constructor. The fresh fixed-length result has exactly the
requested bytes. The source cell is preserved. -/
theorem standard_local (ins : Record r h false access)
    (source : h.objects o = some (filled r.arrayBufferProto b))
    (data : b.data = some (.localBytes xs)) (size : b.byteLength = xs.length)
    (fresh : h.objects target = none) (small : xs.length < 2^53)
    (left : first ≤ xs.length) (right : last ≤ xs.length) :
    ∃ z, Runs (ecmaDispatch r) h (sliceArrayBuffer r false (.object o)
      (ArrayFn.number first) (ArrayFn.number last)) z (.ok (.object target)) ∧
      z.objects o = h.objects o ∧
      z.objects target = some (instanceBytes r (slice xs first (last-first))) := by
  let n := last-first
  have fits : first+n ≤ xs.length := by unfold n; omega
  have room : n ≤ (zeros n).length := by simp [zeros]
  have diff : o ≠ target := by rintro rfl; rw [source] at fresh; contradiction
  let base := ready h target r.arrayBufferProto n none
  let dst := localSlots n none
  let obj := filled r.arrayBufferProto dst
  let z := localResult base target obj dst xs (zeros n) first n
  have live : base.objects target = some obj := ready_at ..
  have same : base.objects o = h.objects o := unchanged diff ..
  have bytesEq : payload xs (zeros n) first n = slice xs first n := by
    have count := slice_length fits
    unfold payload
    rw [Nat.min_eq_left (by omega),replaceBytes,count]
    simp [zeros]
  refine ⟨z,?_,?_,?_⟩
  · rw [local_begin source (src := b) rfl (by simp [BufferSlots.isShared,data]),
        ite_eq_right (by simp [BufferSlots.detached,data]),size]
    apply selected (absolute _ r _ small left)
      (show ArrayMoves.finishAt (ecmaDispatch r) r (ArrayFn.number last) xs.length h h
        (.ok last) from absolute _ r _ small right)
      (create_fixed ins source fresh (show n < 2^53 by omega))
    exact (local_after (same.trans source) (src := b) rfl data size live
      (dst := dst) rfl rfl (List.length_replicate ..).symm (Ne.symm diff) room).mpr ⟨rfl,rfl⟩
  · unfold z localResult
    split
    · exact (Heap.get_other _ _ _ _ diff).trans same
    · exact same
  · have made := local_lookup (xs := xs) (first := first) (r := r) room live
      (by simp [obj,dst,localSlots,zeros]) (List.length_replicate ..)
    rw [bytesEq] at made
    exact made

def region (id n : Nat) : Payload := ⟨id,n,none,by simp⟩

theorem available (h : Heap) (target p : ObjectId) (id n : Nat) :
    (region id n).Available (fixedReady h target p id n) target := by
  refine ⟨?_,_,fixed_at h target p id n,rfl⟩
  intro i k size
  simp only [Payload.size,region,reduceCtorEq,ite_false] at size
  split at size
  · rename_i eq
    subst i
    cases size
    simp [fixedReady,initialized,emit,install,Heap.set]
  · contradiction

/-- The shared constructor creates its own block (and initialization
events), followed by one unordered read/write pair for each copied byte.
Read payload choices are subsequently subject to memory-model validity. -/
theorem standard_shared (ins : Record r h true access)
    (source : h.objects o = some (filled r.sharedArrayBufferProto msg.slots))
    (valid : msg.Available h o) (fixed : msg.lengthBlock = none)
    (fresh : h.objects target = none) (free : h.sharedBlocks id = none)
    (small : msg.capacity < 2^53) (left : first ≤ msg.capacity) (right : last ≤ msg.capacity)
    (chosen : Bytes) (amount : chosen.length = last-first) :
    let base := fixedReady h target r.sharedArrayBufferProto id (last-first)
    Runs (ecmaDispatch r) h (sliceArrayBuffer r true (.object o)
      (ArrayFn.number first) (ArrayFn.number last))
      (emit base (pairEvents msg.data first id 0 (List.range (last-first)) chosen))
      (.ok (.object target)) := by
  intro base
  have distinct : msg.data ≠ id := by
    intro eq
    rw [← eq,(Payload.backing valid).1] at free
    contradiction
  rw [shared_begin valid]
  have observed : length (ecmaDispatch r) msg h h msg.capacity := by
    rw [length,fixed]; exact ⟨rfl,rfl⟩
  refine ⟨_,_,observed,?_⟩
  apply selected (absolute _ r _ small left)
    (show ArrayMoves.finishAt (ecmaDispatch r) r (ArrayFn.number last) msg.capacity h h
      (.ok last) from absolute _ r _ small right)
    (create_shared ins source fresh (by omega) free)
  have now := available h target r.sharedArrayBufferProto id (last-first)
  rw [shared_after now (src := msg) (first := first) (count := last-first) distinct (by omega) (Nat.le_refl _)]
  exact ⟨base,last-first,⟨rfl,rfl⟩,by rw [ite_eq_right (Nat.lt_irrefl _)]; exact ⟨_,amount,rfl,rfl⟩⟩

end Ecma262.Runtime.BufferSlice
