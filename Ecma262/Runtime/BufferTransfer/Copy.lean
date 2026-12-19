module

public import Ecma262.Runtime.BufferTransfer.Allocation

@[expose] public section

namespace Ecma262.Runtime.BufferTransfer
open BufferConstructors ReferenceRecords StandardObjects
open TemplateAudit (Exact)
open WeakConstructors (Entry enter)
open Memory (Bytes)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r base : Realm} {h m z : Heap} {o t p fn : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {recv len : Value} {args : List Value} {access : SharedAccess}
    {c : Cell} {b : BufferSlots} {n i cap : Nat} {limit : Option Nat}
    {keep : Bool} {xs : Bytes} {err : Abrupt}
local notation "dispatch" => ecmaDispatch base opts host policy

open DataBlocks (zeros local_copy)
open BufferConstructors.Resize (copied copied_byte copied_length)

/-- The allocated slots with the copied byte block installed. In
particular there is no detach key on the new object. -/
def destination (xs : Bytes) (n : Nat) (limit : Option Nat) : BufferSlots :=
  {localSlots n limit with data := some (.localBytes (copied xs n))}

def filledHeap (h : Heap) (t p : ObjectId) (xs : Bytes) (n : Nat) (limit : Option Nat) : Heap :=
  (ready h t p n limit).set t (filled p (destination xs n limit))

def finish (h : Heap) (o t p : ObjectId) (c : Cell) (b : BufferSlots)
    (xs : Bytes) (n : Nat) (limit : Option Nat) : Heap :=
  (filledHeap h t p xs n limit).set o {c with buffer := some (detachedSlots b)}

theorem ready_other (ne : o ≠ t) :
    (ready h t p n limit).objects o = h.objects o := by
  cases limit <;> simp only [ready,staged,Option.isSome_none,Option.isSome_some,
    Bool.false_eq_true,ite_false,ite_true,Heap.get_other _ _ _ _ ne]

theorem filled_other (ne : o ≠ t) :
    (filledHeap h t p xs n limit).objects o = h.objects o :=
  (Heap.get_other _ _ _ _ ne).trans (ready_other ne)

theorem copied_into {k : Unit → Program α} :
    Runs δ (ready h t p n limit) (Program.bind
      (copyIntoBuffer t (.localBytes xs) 0 (min n xs.length)) k) z out ↔
      Runs δ (filledHeap h t p xs n limit) (k ()) z out := by
  have copy : Exact δ (ready h t p n limit)
      (copyDataBlockBytes (.localBytes (zeros n)) 0 (.localBytes xs) 0 (min n xs.length))
      (ready h t p n limit) (.localBytes (copied xs n)) :=
    fun _ _ => local_copy (by omega) (by simp [zeros,Nat.min_le_left])
  simp only [copyIntoBuffer,Bind.bind,Program.bind_assoc]
  rw [read_slots (ready_at ..) (b := localSlots n limit) rfl]
  simp only [EnvironmentRecords.required_iff,localSlots,Option.some.injEq,exists_eq_left',
    ProxyAudit.exact_bind copy]
  exact write_slots (ready_at ..) (destination xs n limit)

def commit (o t : ObjectId) (b : BufferSlots) (n : Nat) : Program ObjectId := do
  copyIntoBuffer t (← required b.data) 0 (min n b.byteLength)
  detachArrayBuffer o
  return t

/-- From the end of allocation to detachment there are no callbacks
or allocation points. On a fresh destination and live local source
the asserted non-abrupt detachment is justified. -/
theorem commit_exact (found : h.objects o = some c) (slot : c.buffer = some b)
    (data : b.data = some (.localBytes xs)) (size : b.byteLength = xs.length)
    (openKey : b.detachKey = none) (ne : o ≠ t) :
    Exact δ (ready h t p n limit) (commit o t b n)
      (finish h o t p c b xs n limit) t := by
  have detach : Exact δ (filledHeap h t p xs n limit) (detachArrayBuffer o)
      (finish h o t p c b xs n limit) () := by
    intro last answer
    have localKind : b.isShared = false := by simp [BufferSlots.isShared,data]
    rw [detach_iff ((filled_other ne).trans found) slot localKind,openKey]
    rfl
  intro last answer
  simp only [commit,Bind.bind,data,size,EnvironmentRecords.required_iff,Option.some.injEq,
    exists_eq_left',copied_into,ProxyAudit.exact_bind detach]
  exact ArrayInstances.done_iff

theorem destination_bytes (xs : Bytes) (n : Nat) (limit : Option Nat) :
    ∃ fresh : Bytes, (destination xs n limit).data = some (.localBytes fresh) ∧
      fresh.length = n ∧
      (∀ i, fresh[i]? = if i < n then if i < xs.length then xs[i]? else some 0 else none) ∧
      (destination xs n limit).byteLength = n ∧
      (destination xs n limit).maxByteLength = limit ∧
      (destination xs n limit).detachKey = none ∧
      (destination xs n limit).fixed = limit.isNone :=
  ⟨_,rfl,copied_length xs n,copied_byte xs n,rfl,rfl,rfl,rfl⟩

/-- Slot-level and frame consequences of the exact output heap. -/
theorem post (found : h.objects o = some c) (slot : c.buffer = some b)
    (data : b.data = some (.localBytes xs)) (ne : o ≠ t) (p : ObjectId) (n : Nat)
    (limit : Option Nat) :
    let z := finish h o t p c b xs n limit
    z.objects o = some {c with buffer := some (detachedSlots b)} ∧
    z.objects t = some (filled p (destination xs n limit)) ∧
    (∀ j, j ≠ t → j ≠ o → z.objects j = h.objects j) ∧
    z.detachments o = h.detachments o + 1 ∧ z.memoryEvents = h.memoryEvents := by
  intro z
  have here : (filledHeap h t p xs n limit).objects o = some c := (filled_other ne).trans found
  have same : (filledHeap h t p xs n limit).detachments o = h.detachments o := by
    cases limit <;> simp [filledHeap,ready,staged,Heap.set,ne]
  refine ⟨Heap.get_set ..,(Heap.get_other _ _ _ _ ne.symm).trans (Heap.get_set ..),
    fun j a b => (Heap.get_other _ _ _ _ b).trans (filled_other a),?_,?_⟩
  · change (if _ then _ else _) = _
    simp [here,slot,detachedSlots,BufferSlots.detached,data,same]
  · cases limit <;> rfl

end Ecma262.Runtime.BufferTransfer
