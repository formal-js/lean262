module

public import Ecma262.Runtime.BufferTransfer.Methods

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

theorem after_read (found : h.objects o = some c) (slot : c.buffer = some b) :
    Runs δ h (move r o keep n) z out ↔
    if b.detached || b.detachKey.isSome then z = h ∧ out = .error (.fault .typeError)
    else Runs δ h (Program.bind
      (allocateArrayBuffer r r.arrayBufferConstructor n (capacity keep b))
      (fun t => commit o t b n)) z out := by
  unfold move
  simp only [Bind.bind]
  rw [read_slots found slot]
  split
  · exact EnvironmentRecords.finish_iff
  · rfl

theorem success (ok : Intrinsic r h) (found : h.objects o = some c) (slot : c.buffer = some b)
    (data : b.data = some (.localBytes xs)) (size : b.byteLength = xs.length)
    (openKey : b.detachKey = none) (free : h.objects t = none)
    (room : Limits dispatch h t r.arrayBufferProto n (capacity keep b)) :
    Runs dispatch h (move r o keep n)
      (finish h o t r.arrayBufferProto c b xs n (capacity keep b)) (.ok t) := by
  rw [after_read found slot,ite_eq_right (by simp [openKey,BufferSlots.detached,data])]
  have ne : o ≠ t := by rintro rfl; rw [found] at free; contradiction
  exact Runs.bind_normal (local_success ok.read.run free room)
    (commit_exact found slot data size openKey ne).run

theorem unchanged (ok : Intrinsic r h) (found : h.objects o = some c) (slot : c.buffer = some b)
    (data : b.data = some (.localBytes xs)) (size : b.byteLength = xs.length)
    (openKey : b.detachKey = none) (free : h.objects t = none)
    (room : Limits dispatch h t r.arrayBufferProto b.byteLength b.maxByteLength) :
    Runs dispatch h (arrayBufferCopyAndDetach r (.object o) .undefined true)
      (finish h o t r.arrayBufferProto c b xs b.byteLength b.maxByteLength) (.ok t) := by
  change run dispatch _ _ _ _
  rw [run_transfer,unspecified found slot (by simp [BufferSlots.isShared,data])]
  exact success ok found slot data size openKey free room

end Ecma262.Runtime.BufferTransfer
