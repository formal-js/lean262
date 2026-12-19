module

public import Ecma262.Runtime.OperatorsAudit.Binary
public import Ecma262.Runtime.BufferTransfer.Public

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

/-- Receivers which lack the slot, or have a shared data block.
A missing object identity is not a language value in a well-formed
heap and has no fabricated outcome here. -/
def Rejected (h : Heap) (recv : Value) : Prop :=
  match recv with
  | .object o => ∃ c, h.objects o = some c ∧ ∀ b, c.buffer = some b → b.isShared = true
  | _ => True

theorem reject (bad : Rejected h recv) :
    transfer δ r recv len keep h z out ↔ z = h ∧ out = .error (.fault .typeError) := by
  cases recv <;> simp only [transfer,BufferPublic.receiver,ArgumentAudit.expectObject,followed_success,
    followed_failure,ReferenceRecords.failure]
  rename_i obj
  obtain ⟨c,found,no⟩ := bad
  rw [OperatorsAudit.followed_assoc,followed]
  constructor
  · rintro (⟨_,_,⟨_,see,rfl,eq⟩,tail⟩ | ⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    cases see.symm.trans found
    cases check : c.buffer with
    | none => simp only [check,followed_failure] at tail; exact tail
    | some b => simp [check,no _ check,followed_failure] at tail; exact tail
  · intro done
    refine .inl ⟨_,_,⟨_,found,rfl,rfl⟩,?_⟩
    cases check : c.buffer with
    | none => simp only [followed_failure];exact done
    | some b => simp [no _ check,followed_failure];exact done

theorem blocked (found : h.objects o = some c) (slot : c.buffer = some b)
    (bad : b.detached = true ∨ b.detachKey ≠ none) :
    Runs δ h (move r o keep n) z out ↔ z = h ∧ out = .error (.fault .typeError) := by
  rw [after_read found slot]
  rcases bad with off|key
  · simp [off]
  · cases test : b.detachKey <;> simp_all

/-- An abrupt conversion is propagated with all mutations performed
by that conversion, even if the buffer was detached or keyed. -/
theorem conversion_error (found : h.objects o = some c) (slot : c.buffer = some b)
    (localKind : b.isShared = false) (failure : requested δ r len b h z (.error err)) :
    Runs δ h (arrayBufferCopyAndDetach r (.object o) len keep) z (.error err) := by
  change run δ _ _ _ _
  rw [run_transfer,after_receiver found slot localKind]
  exact .inr ⟨_,failure,rfl⟩

theorem conversion_detaches {c' : Cell} {b' : BufferSlots}
    (found : h.objects o = some c) (slot : c.buffer = some b) (localKind : b.isShared = false)
    (request : requested δ r len b h m (.ok n))
    (now : m.objects o = some c') (current : c'.buffer = some b') (gone : b'.detached = true) :
    Runs δ h (arrayBufferCopyAndDetach r (.object o) len keep) m (.error (.fault .typeError)) := by
  change run δ _ _ _ _
  rw [run_transfer,after_receiver found slot localKind]
  exact .inl ⟨_,_,request,(blocked now current (.inl gone)).mpr ⟨rfl,rfl⟩⟩

/-- A range error from conversion wins over the later detach/key
check. A shared receiver fails before this conversion. -/
theorem infinite (found : h.objects o = some c) (slot : c.buffer = some b)
    (localKind : b.isShared = false) (sign : Bool) :
    transfer δ r (.object o) (.number (.inf sign)) keep h z out ↔
      z = h ∧ out = .error (.fault .rangeError) := by
  rw [after_receiver found slot localKind,
    show requested δ r (.number (.inf sign)) b = ReferenceRecords.failure .rangeError from rfl,
    followed_failure]
  rfl

def FaultResult (r : Realm) (h : Heap) (fault : Fault) (z : Heap) (out : Outcome Value) :=
  ∃ id, h.objects id = none ∧ z = h.set id (errorCell (r.errorProto (.native fault))) ∧
    out = .error (.thrown (.object id))

theorem raised {fault : Fault} (ins : Record r h false access)
    (link : Link r h false (label keep) 0 (code keep) fn)
    (fail : ∀ m res, transfer dispatch r recv (argument args 0) keep (enter h r fn) m res ↔
      m = enter h r fn ∧ res = .error (.fault fault)) :
    Runs dispatch h (publicCall r false (label keep) recv args) z out ↔
      FaultResult r h fault z out := by
  rw [observed ins link]
  cases out with
  | ok v => simp [ArrayPublic.observe,body_ok,fail,FaultResult]
  | error e =>
    simp only [ArrayPublic.observe,body_fail,fail,FaultResult]
    constructor
    · rintro ⟨_,_,_,⟨rfl,eq⟩,pub,rfl⟩
      cases eq
      obtain ⟨id,free,rfl,rfl⟩ := pub
      exact ⟨id,free,rfl,rfl⟩
    · rintro ⟨id,free,rfl,eq⟩
      cases eq
      exact ⟨_,_,.fault fault,⟨rfl,rfl⟩,⟨id,free,rfl,rfl⟩,rfl⟩

theorem public_reject (ins : Record r h false access)
    (bad : Rejected h recv) (keep : Bool) (args : List Value) :
    Runs dispatch h (publicCall r false (label keep) recv args) z out ↔
      FaultResult r h .typeError z out := by
  obtain ⟨_,link⟩ := entry ins keep
  apply raised ins link
  intro m res
  apply reject
  cases recv <;> exact bad

theorem failure_preserves (ins : Record r h false access)
    (link : Link r h false (label keep) 0 (code keep) fn)
    (found : h.objects o = some c) (slot : c.buffer = some b)
    (data : b.data = some (.localBytes xs)) (size : b.byteLength = xs.length)
    (length : Direct b (argument args 0) n)
    (bad : Runs dispatch h (publicCall r false (label keep) (.object o) args) z (.error err)) :
    z.objects o = some c ∧ z.detachments o = h.detachments o := by
  obtain ⟨m,last,e,err,pub,rfl⟩ := (public_failure ins link found slot data size length).mp bad
  have fact : m.objects o = some c ∧ m.detachments o = h.detachments o ∧ ∃ f, e = .fault f := by
    split at err
    · obtain ⟨rfl,rfl⟩ := err
      exact ⟨found,rfl,_,rfl⟩
    · obtain ⟨rfl,same,time,_⟩ := refusal (h := enter h r fn) found err
      exact ⟨same,time,_,rfl⟩
  obtain ⟨same,time,f,rfl⟩ := fact
  obtain ⟨id,free,rfl,_⟩ := pub
  have ne : o ≠ id := by rintro rfl; rw [same] at free; contradiction
  exact ⟨(Heap.get_other _ _ _ _ ne).trans same,by simp [Heap.set,ne,time]⟩

end Ecma262.Runtime.BufferTransfer
