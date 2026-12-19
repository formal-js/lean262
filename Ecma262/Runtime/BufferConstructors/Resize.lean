module

public import Ecma262.Runtime.BufferConstructors.Slots

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.BufferConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

namespace Resize
open DataBlocks Memory Sharing
variable {δ : Dispatch} {r : Realm} {h mid base final : Heap} {o p nt : ObjectId}
  {c : Cell} {b : BufferSlots} {n cap i d : Nat} {limit : Option Nat}
variable {xs : Bytes} {v : Value} {out : Outcome Value}

def copied (xs : Bytes) (n : Nat) :=
  replaceBytes (zeros n) 0 (slice xs 0 (min n xs.length))

theorem copied_length (xs : Bytes) (n : Nat) : (copied xs n).length = n := by
  unfold copied
  rw [replace_length (by simp [slice,zeros];omega)]
  simp [zeros]

theorem copied_byte (xs : Bytes) (n i : Nat) :
    (copied xs n)[i]? =
      if i < n then if i < xs.length then xs[i]? else some 0 else none := by
  unfold copied
  rw [at_byte (by simp [slice,zeros];omega)]
  by_cases a : i < n <;> by_cases b : i < xs.length <;>
    simp [slice,zeros,a,b,Nat.lt_min] <;> omega

def updated (b : BufferSlots) (xs : Bytes) (n : Nat) : BufferSlots :=
  {b with data := some (.localBytes (copied xs n)),byteLength := n,retired := b.retired ++ [xs]}

def store (h : Heap) (o : ObjectId) (c : Cell) (b : BufferSlots) (xs : Bytes) (n : Nat) :=
  h.set o {c with buffer := some (updated b xs n)}

def fallback (o : ObjectId) (n : Nat) : Program Value := do
  let src ← bufferSlots o
  let .packed old ← required src.data | required none
  let fresh ← createByteDataBlock n
  let block ← copyDataBlockBytes fresh 0 (.packed old) 0 (min n src.byteLength)
  setBufferSlots o {src with data := some block,byteLength := n,retired := src.retired ++ [old.view]}
  return .undefined

def checked (o : ObjectId) (n : Nat) : Program Value := do
  let src ← bufferSlots o
  if src.detached then return ← .raise .typeError
  let cap ← required src.maxByteLength
  if n > cap then return ← .raise .rangeError
  if ← hostResizeArrayBuffer o n then return .undefined
  fallback o n

/-- ToIndex runs only after the initial receiver checks. It can run
arbitrary ECMAScript code. The next read therefore uses the resulting
heap, including possible detachment or replacement of the backing. -/
theorem after_receiver (found : h.objects o = some c) (slot : c.buffer = some b)
    (kind : b.isShared = false) (limit : b.maxByteLength = some cap) :
    Runs δ h (resizeArrayBuffer r (.object o) v) final out ↔
      Runs δ h (Program.bind (interpret (toIndex r.options v)) (checked o)) final out := by
  unfold resizeArrayBuffer
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,receiver found slot kind]
  simp only [limit]
  rfl

theorem detached_iff (found : h.objects o = some c) (slot : c.buffer = some b)
    (off : b.detached = true) :
    Runs δ h (checked o n) final out ↔ final = h ∧ out = .error (.fault .typeError) := by
  unfold checked
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,read_slots found slot,off]
  exact EnvironmentRecords.finish_iff

private theorem known {body : Program α} {k : α → Program β} {res : Outcome β} {answer : Outcome α}
    (once : ∀ {m z}, Runs δ h body m z ↔ m = h ∧ z = answer) :
    Runs δ h (Program.bind body k) final res ↔ Runs δ h (Conventions.continueWith k answer) final res := by
  rw [Conventions.steps_iff]
  constructor
  · rintro ⟨_,_,start,tail⟩
    obtain ⟨rfl,rfl⟩ := once.mp start
    exact tail
  · exact fun tail => ⟨_,_,once.mpr ⟨rfl,rfl⟩,tail⟩

theorem fallback_iff (found : h.objects o = some c) (slot : c.buffer = some b)
    (bytes : b.data = some (.localBytes xs)) (size : b.byteLength = xs.length) :
    Runs δ h (fallback o n) final out ↔
      if n < 2^53 ∧ δ.host.canAllocate h n false = true then
        final = store h o c b xs n ∧ out = .ok .undefined
      else final = h ∧ out = .error (.fault .rangeError) := by
  unfold fallback
  simp only [Bind.bind]
  rw [read_slots found slot,bytes,EnvironmentRecords.required_iff]
  simp only [Option.some.injEq,exists_eq_left',size,DataBlock.localBytes,LocalBytes.view_load]
  rw [known (create n)]
  split
  · simp only [Conventions.continueWith]
    rw [show DataBlock.packed (LocalBytes.load xs) = DataBlock.localBytes xs from rfl]
    rw [known (local_copy (by omega : 0 + min n xs.length ≤ xs.length)
      (by simp [zeros,Nat.min_le_left] : 0 + min n xs.length ≤ (zeros n).length))]
    simp only [Conventions.continueWith]
    rw [write_slots found]
    exact EnvironmentRecords.finish_iff
  · exact EnvironmentRecords.finish_iff

/-- Both outcomes for the default unhandled hook. An over-limit
request avoids the hook entirely. No result of an earlier capacity
reservation is used to justify the current allocation. -/
theorem checked_iff (found : h.objects o = some c) (slot : c.buffer = some b)
    (bytes : b.data = some (.localBytes xs)) (size : b.byteLength = xs.length)
    (limit : b.maxByteLength = some cap) (standard : δ.host.resizeBuffer o n = .done false) :
    Runs δ h (checked o n) final out ↔
      if n ≤ cap ∧ n < 2^53 ∧ δ.host.canAllocate h n false = true then
        final = store h o c b xs n ∧ out = .ok .undefined
      else final = h ∧ out = .error (.fault .rangeError) := by
  have present : BufferHook.slots h o = some b := by simp [BufferHook.slots,found,slot]
  have attached : b.detached = false := by simp [BufferSlots.detached,bytes]
  unfold checked
  simp only [Bind.bind]
  rw [read_slots found slot,attached,ite_eq_right (by decide),limit,EnvironmentRecords.required_iff]
  simp only [Option.some.injEq,exists_eq_left']
  by_cases over : n > cap
  · rw [ite_eq_left over,ite_eq_right (fun yes => Nat.not_le.mpr over yes.1)]
    exact EnvironmentRecords.finish_iff
  · rw [ite_eq_right over,known (BufferHook.default_resize present attached standard)]
    simp only [Nat.le_of_not_gt over,true_and]
    exact fallback_iff found slot bytes size

theorem standard_iff (found : h.objects o = some c) (slot : c.buffer = some b)
    (bytes : b.data = some (.localBytes xs)) (size : b.byteLength = xs.length)
    (limit : b.maxByteLength = some cap) (small : n < 2^53)
    (standard : δ.host.resizeBuffer o n = .done false) :
    Runs δ h (resizeArrayBuffer r (.object o) (.number (Number.ofInt n))) final out ↔
      if n ≤ cap ∧ δ.host.canAllocate h n false = true then
        final = store h o c b xs n ∧ out = .ok .undefined
      else final = h ∧ out = .error (.fault .rangeError) := by
  have localKind : b.isShared = false := by simp [BufferSlots.isShared,bytes,DataBlock.localBytes]
  rw [after_receiver found slot localKind limit,Grow.index_number _ small]
  have answer := checked_iff (cap := cap) (final := final) (out := out) found slot bytes size limit standard
  simp only [small,true_and] at answer
  exact answer

end Resize
end Ecma262.Runtime.BufferConstructors
