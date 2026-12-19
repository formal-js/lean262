module

public import Ecma262.Runtime.BufferTransfer.Complete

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

open BufferPublic (Link publicCall)

/-- Two non-observable cases of the length step. In general
requested is effectful, even if the source is already detached. -/
inductive Direct (b : BufferSlots) : Value → Nat → Prop where
  | current : Direct b .undefined b.byteLength
  | number (n : Nat) (small : n < 2^53) : Direct b (.number (.ofInt n)) n

theorem Direct.exact (length : Direct b len n) (found : h.objects o = some c)
    (slot : c.buffer = some b) (localKind : b.isShared = false) :
    transfer δ r (.object o) len keep h z out ↔ Runs δ h (move r o keep n) z out := by
  cases length with
  | current => exact unspecified found slot localKind
  | number _ small => exact numeric found slot localKind small

theorem entry (ins : Record r h false access) (keep : Bool) :
    ∃ fn, Link r h false (label keep) 0 (code keep) fn := by
  apply BufferPublic.entry ins
  cases keep <;> decide

theorem observed (ins : Record r h false access)
    (link : Link r h false (label keep) 0 (code keep) fn) :
    Runs dispatch h (publicCall r false (label keep) recv args) z out ↔
      ArrayPublic.observe r fn (body dispatch r recv (argument args 0) keep) h z out := by
  have read := BufferPublic.lookup (initial := base) (opts := opts) (host := host) (policy := policy) ins link
  change Runs _ _ (Program.bind (get _ _) (fun v => call v recv args)) _ _ ↔ _
  rw [ProxyAudit.exact_bind read]
  exact BufferPublic.action link.2 run_method

theorem body_ok :
    body δ r recv len keep h z (.ok value) ↔
      ∃ t, transfer δ r recv len keep h z (.ok t) ∧ value = .object t := by
  simp only [body,followed_ok,ReferenceRecords.success,Except.ok.injEq]
  constructor
  · rintro ⟨_,_,step,rfl,rfl⟩
    exact ⟨_,step,rfl⟩
  · rintro ⟨_,step,rfl⟩
    exact ⟨_,_,step,rfl,rfl⟩

theorem body_fail :
    body δ r recv len keep h z (.error err) ↔ transfer δ r recv len keep h z (.error err) := by
  simp [body,followed_error,ReferenceRecords.success]

/-- Public transfer, including installed method dispatch, the
approval of both allocation requests in their actual execution
contexts, and full context restoration. -/
theorem public_normal (ins : Record r h false access)
    (link : Link r h false (label keep) 0 (code keep) fn)
    (found : h.objects o = some c) (slot : c.buffer = some b)
    (data : b.data = some (.localBytes xs)) (size : b.byteLength = xs.length)
    (length : Direct b (argument args 0) n) :
    Runs dispatch h (publicCall r false (label keep) (.object o) args) z (.ok (.object t)) ↔
      b.detachKey = none ∧ h.objects t = none ∧
      Limits dispatch (enter h r fn) t r.arrayBufferProto n (capacity keep b) ∧
      z = finish h o t r.arrayBufferProto c b xs n (capacity keep b) := by
  have kind : b.isShared = false := by simp [BufferSlots.isShared,data]
  have back : {finish (enter h r fn) o t r.arrayBufferProto c b xs n (capacity keep b)
      with contexts := h.contexts} = finish h o t r.arrayBufferProto c b xs n (capacity keep b) := by
    generalize capacity keep b = lim
    cases lim <;> rfl
  rw [observed ins link,ArrayPublic.observe]
  simp only [body_ok,length.exact (h := enter h r fn) found slot kind,
    normal ((intrinsic ins).entered fn) found slot data size,Value.object.injEq]
  constructor
  · rintro ⟨_,⟨_,⟨unlocked,free,room,rfl⟩,rfl⟩,rfl⟩
    exact ⟨unlocked,free,room,back⟩
  · rintro ⟨unlocked,free,room,rfl⟩
    exact ⟨_,⟨t,⟨unlocked,free,room,rfl⟩,rfl⟩,back.symm⟩

theorem public_failure (ins : Record r h false access)
    (link : Link r h false (label keep) 0 (code keep) fn)
    (found : h.objects o = some c) (slot : c.buffer = some b)
    (data : b.data = some (.localBytes xs)) (size : b.byteLength = xs.length)
    (length : Direct b (argument args 0) n) :
    Runs dispatch h (publicCall r false (label keep) (.object o) args) z (.error err) ↔
      ∃ m last reason,
        (if b.detachKey.isSome then m = enter h r fn ∧ reason = .fault .typeError
         else allocated dispatch r n (capacity keep b) (enter h r fn) m (.error reason)) ∧
        CollectionAbrupt.Published r m reason last err ∧ z = {last with contexts := h.contexts} := by
  have kind : b.isShared = false := by simp [BufferSlots.isShared,data]
  rw [observed ins link,ArrayPublic.observe]
  simp only [body_fail,length.exact (h := enter h r fn) found slot kind,
    error ((intrinsic ins).entered fn) found slot data size]

end Ecma262.Runtime.BufferTransfer
