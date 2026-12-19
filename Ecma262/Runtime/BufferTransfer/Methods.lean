module

public import Ecma262.Runtime.BufferTransfer.Copy
public import Ecma262.Runtime.BufferPublic
public import Ecma262.Runtime.OperatorsAudit.Coercion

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

open OperatorsAudit (coercion run_coercion)
open BufferPublic (publicCall Link)

def label (keep : Bool) := if keep then lit "transfer" else lit "transferToFixedLength"

def code (keep : Bool) : ArrayBufferMethod :=
  if keep then .transfer else .transferToFixedLength

def capacity (keep : Bool) (b : BufferSlots) := if keep then b.maxByteLength else none

def requested (δ : Dispatch) (r : Realm) (len : Value) (initial : BufferSlots) :=
  if len = .undefined then success initial.byteLength
  else coercion δ (toIndex r.options len)

def move (r : Realm) (o : ObjectId) (keep : Bool) (n : Nat) : Program ObjectId := do
  let src ← bufferSlots o
  if src.detached || src.detachKey.isSome then return ← .raise .typeError
  let t ← allocateArrayBuffer r r.arrayBufferConstructor n (capacity keep src)
  commit o t src n

/-- The length is converted after the initial receiver check and
before the second slot observation, even on a detached receiver. -/
def transfer (δ : Dispatch) (r : Realm) (recv len : Value) (keep : Bool) :=
  followed (BufferPublic.receiver recv false) fun (o,initial) =>
  followed (requested δ r len initial) fun n =>
    run δ (move r o keep n)

def body (δ : Dispatch) (r : Realm) (recv len : Value) (keep : Bool) :=
  followed (transfer δ r recv len keep) fun t => success (Value.object t)

theorem split :
    arrayBufferCopyAndDetach r recv len keep =
    (do
      let (o,b) ← arrayBufferReceiver recv false
      let n ← if len = .undefined then pure b.byteLength else interpret (toIndex r.options len)
      move r o keep n) := rfl

theorem run_transfer :
    run δ (arrayBufferCopyAndDetach r recv len keep) = transfer δ r recv len keep := by
  rw [split]
  simp only [transfer,Bind.bind,run_bind,BufferPublic.run_receiver]
  apply congrArg (followed _)
  funext pair
  cases pair
  unfold requested
  split
  · simp only [pure,run_bind,run_done]
  · rw [run_bind,run_coercion]

theorem run_method :
    run δ (arrayBufferMethod r (code keep) recv args) =
      body δ r recv (argument args 0) keep := by
  cases keep <;> simp only [code,Bool.false_eq_true,ite_false,ite_true,arrayBufferMethod,
    Bind.bind,pure,run_bind,run_done,run_transfer,body] <;> rfl

theorem public_transfer (ins : Record r h false access)
    (recv : Value) (args : List Value) (keep : Bool) :
    ∃ fn, Link r h false (label keep) 0 (code keep) fn ∧
      ∀ z out, Runs dispatch h (publicCall r false (label keep) recv args) z out ↔
        ArrayPublic.observe r fn (body dispatch r recv (argument args 0) keep) h z out := by
  apply BufferPublic.all_methods ins _ run_method
  cases keep <;> decide

theorem success_iff :
    Runs δ h (arrayBufferCopyAndDetach r recv len keep) z (.ok t) ↔
    ∃ first o b, BufferPublic.receiver recv false h first (.ok (o,b)) ∧
      ∃ m n, requested δ r len b first m (.ok n) ∧ Runs δ m (move r o keep n) z (.ok t) := by
  change run δ _ _ _ _ ↔ _
  rw [run_transfer]
  simp only [transfer,followed_ok,Prod.exists,run]

theorem abrupt_iff :
    Runs δ h (arrayBufferCopyAndDetach r recv len keep) z (.error err) ↔
    BufferPublic.receiver recv false h z (.error err) ∨
    ∃ first o b, BufferPublic.receiver recv false h first (.ok (o,b)) ∧
      (requested δ r len b first z (.error err) ∨
      ∃ m n, requested δ r len b first m (.ok n) ∧ Runs δ m (move r o keep n) z (.error err)) := by
  change run δ _ _ _ _ ↔ _
  rw [run_transfer]
  simp only [transfer,followed_error,Prod.exists,run]

theorem after_receiver (found : h.objects o = some c) (slot : c.buffer = some b)
    (localKind : b.isShared = false) :
    transfer δ r (.object o) len keep h z out ↔
      followed (requested δ r len b) (fun n => run δ (move r o keep n)) h z out := by
  rw [← run_transfer,split]
  simp only [Bind.bind,run,receiver found slot localKind]
  change run δ _ _ _ _ ↔ _
  unfold requested
  split
  · simp only [pure,run_bind,run_done]
  · rw [run_bind,run_coercion]

theorem unspecified (found : h.objects o = some c) (slot : c.buffer = some b)
    (localKind : b.isShared = false) :
    transfer δ r (.object o) .undefined keep h z out ↔
      Runs δ h (move r o keep b.byteLength) z out := by
  rw [after_receiver found slot localKind,requested,ite_eq_left rfl,followed_success]
  rfl

theorem numeric (found : h.objects o = some c) (slot : c.buffer = some b)
    (localKind : b.isShared = false) (small : n < 2^53) :
    transfer δ r (.object o) (.number (.ofInt n)) keep h z out ↔
      Runs δ h (move r o keep n) z out := by
  rw [after_receiver found slot localKind,requested,ite_eq_right (by intro bad; cases bad),
    Sharing.Grow.index_number _ small,coercion,followed_success]
  rfl

end Ecma262.Runtime.BufferTransfer
