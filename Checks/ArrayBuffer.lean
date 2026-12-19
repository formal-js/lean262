import Ecma262.Runtime.BufferHook
import Ecma262.Runtime.ArrayBuffer

namespace Checks.ArrayBuffer
open Ecma262 Ecma262.Runtime

theorem requires_new (r : Realm) (shared : Bool) (args : List Value) :
    arrayBufferConstructor r shared none args = .raise .typeError := rfl

theorem range_before_prototype (r : Realm) (ctor : ObjectId) (length cap : Nat)
    (invalid : length > cap) :
    allocateArrayBuffer r ctor length (some cap) = .raise .rangeError ∧
    allocateSharedArrayBuffer r ctor length (some cap) = .raise .rangeError := by
  simp [allocateArrayBuffer,allocateSharedArrayBuffer,invalid]

theorem detach_key_presence :
    detachKeyMatches none (some .undefined) = false ∧
    detachKeyMatches (some .undefined) none = false ∧
    detachKeyMatches (some (.number .nan)) (some (.number .nan)) = true ∧
    detachKeyMatches (some (.number .zero)) (some (.number .negZero)) = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem detached_getters (b : BufferSlots) :
    (detachedSlots b).detached = true ∧
    (detachedSlots b).byteLength = 0 ∧
    maxByteLengthValue (detachedSlots b) = 0 ∧
    (detachedSlots b).fixed = b.fixed ∧
    (detachedSlots b).detachKey = b.detachKey :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem shared_identity (id n m : Nat) :
    sameSharedBlock {data := some (.shared id n)} {data := some (.shared id m)} := by
  simp [sameSharedBlock]

theorem authorized_growth (cur n cap delta : Nat)
    (h : growthStep cur n cap = .compareExchange delta) :
    cur < n ∧ n ≤ cap ∧ cur + delta = n ∧ 0 < delta := by
  unfold growthStep at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases h; omega

theorem retry_equal (n cap : Nat) : growthStep n n cap = .unchanged := by
  simp [growthStep]

theorem race_overtaken (n observed cap : Nat) (larger : n < observed) :
    growthStep observed n cap = .invalid := by
  simp [growthStep,larger,Nat.ne_of_lt larger]

theorem retry_fresh_delta (initial observed n cap : Nat)
    (old : initial < observed) (still : observed < n) (fits : n ≤ cap) :
    growthStep initial n cap = .compareExchange (n-initial) ∧
    growthStep observed n cap = .compareExchange (n-observed) ∧
    n-observed < n-initial := by
  simp only [growthStep]
  (repeat' split) <;> grind

theorem wrong_receiver (r : Realm) (args : List Value) :
    arrayBufferMethod r .resize .null args = .raise .typeError ∧
    arrayBufferMethod r .grow .undefined args = .raise .typeError ∧
    arrayBufferMethod r .transferToFixedLength (.number .zero) args = .raise .typeError :=
  ⟨rfl,rfl,rfl⟩

theorem is_view_primitive (r : Realm) :
    arrayBufferMethod r .isView .undefined [.string JSString.empty] = .done (.boolean false) := rfl


set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

variable {h : Heap} {o : ObjectId} {c : Cell} {b : BufferSlots}

theorem detach_success (δ : Dispatch) (present : h.objects o = some c)
    (live : c.buffer = some b) (localBuffer : b.isShared = false) :
    Runs δ h (detachArrayBuffer o b.detachKey)
      (h.set o {c with buffer := some (detachedSlots b)}) (.ok ()) := by
  have accepted : detachKeyMatches b.detachKey b.detachKey = true := by
    cases b.detachKey <;> simp [detachKeyMatches,Value.sameValue]
  refine .step (.read present) ?_
  simp only [Program.bind,live]
  refine .step .resolve ?_
  simp only [Program.bind,localBuffer,accepted,Bool.false_eq_true,↓reduceIte]
  exact .step (.read present) (.step (.write present) .done)

theorem bad_key_preserves_buffer (δ : Dispatch) (present : h.objects o = some c)
    (live : c.buffer = some b) (localBuffer : b.isShared = false)
    (wrong : detachKeyMatches b.detachKey supplied = false) :
    Runs δ h (detachArrayBuffer o supplied) h (.error (.fault .typeError)) := by
  refine .step (.read present) ?_
  simp only [Program.bind,live]
  refine .step .resolve ?_
  simp only [Program.bind,localBuffer,wrong,Bool.false_eq_true,↓reduceIte]
  exact .done

def localSlots (xs : Memory.Bytes) : BufferSlots :=
  {data := some (.localBytes xs),byteLength := xs.length,maxByteLength := some 4}

def localCell (xs : Memory.Bytes) : Cell :=
  {base := Ordinary.create none,buffer := some (localSlots xs)}

theorem grow_zero_fills (r : Realm) (δ : Dispatch)
    (present : h.objects o = some (localCell [77])) :
    Runs {δ with host := {}} h
      (resizeArrayBuffer r (.object o) (.number (Number.ofInt 3)))
      (h.set o {(localCell [77,0,0]) with buffer := some {localSlots [77,0,0] with retired := [[77]]}}) (.ok .undefined) := by
  have attached : BufferHook.slots h o = some (localSlots [77]) := by
    rw [BufferHook.slots,present]; rfl
  refine .step (.read present) (.step (.read present) (.step .resolve (.step .resolve ?_)))
  refine .step (.resizeBuffer .done (BufferHook.unhandled attached rfl)) ?_
  exact .step (.read present) (.step .resolve (.step .resolve
    (.step .canAllocate (.step (.read present) (.step (.write present) .done)))))

theorem resize_failed_no_write (r : Realm) (δ : Dispatch)
    (present : h.objects o = some (localCell [77]))
    (standard : ∀ n, δ.host.resizeBuffer o n = .done false)
    (denied : δ.host.canAllocate h 3 false = false) :
    Runs δ h (resizeArrayBuffer r (.object o) (.number (Number.ofInt 3)))
      h (.error (.fault .rangeError)) := by
  have attached : BufferHook.slots h o = some (localSlots [77]) := by
    rw [BufferHook.slots,present]; rfl
  refine .step (.read present) (.step (.read present) (.step .resolve (.step .resolve ?_)))
  refine .step (.resizeBuffer ?_ (BufferHook.unhandled attached rfl)) ?_
  · rw [standard]; exact .done
  refine .step (.read present) (.step .resolve (.step .resolve (.step .canAllocate ?_)))
  have length : (Number.ofInt 3).intForBits.toNat = 3 := by decide +kernel
  simp only [length,denied,Program.bind]
  exact .done

def sharedCell (data length : Nat) : Cell :=
  {base := Ordinary.create none,
   buffer := some {data := some (.shared data 4),
                   byteLengthBlock := some (.shared length 8),maxByteLength := some 4}}

/-- Candidate trace of a losing grow from zero to one. The first observation
is zero, then compareExchange sees two and the retry throws RangeError. -/
theorem shared_growth_race (r : Realm) (δ : Dispatch) (data length : Nat)
    (present : h.objects o = some (sharedCell data length)) :
    let region : Memory.Region := ⟨length,0,8⟩
    let events := h.memoryEvents ++ [⟨.read region true true,encodeLength 0 true⟩]
    Runs {δ with host := {}} h (growSharedArrayBuffer r (.object o) (.number Number.one))
      {h with memoryEvents := events ++ [⟨.read region true true,encodeLength 2 true⟩]}
      (.error (.fault .rangeError)) := by
  intro region events
  refine .step (.read present) (.step (.growBuffer .done .fallback) ?_)
  refine .step .agent (.step (.read present) (.step .resolve
    (.step .resolve (.step (.recordRead (chosen := encodeLength 0 true) rfl) ?_))))
  let after := {h with memoryEvents := events ++ [MemoryEntry.mk (.read region true true) (encodeLength 2 true)]}
  refine .loop (.more (h' := after) (next := encodeLength 2 true) ?_ ?_) .done
  · exact .step .canAllocate (.step (.compareExchange (chosen := encodeLength 2 true) rfl rfl rfl) .done)
  · exact .abrupt .done

end Checks.ArrayBuffer
