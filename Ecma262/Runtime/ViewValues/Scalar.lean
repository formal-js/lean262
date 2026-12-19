module

public import Ecma262.Runtime.ViewValues.Snapshot
public import Ecma262.Runtime.OperatorsAudit.Binary

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ViewValues
open ReferenceRecords
open OperatorsAudit (coercion followed_assoc)
open ViewConstructors (cache)
open Memory Sharing DataBlocks

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {h mid last z final : Heap}
  {v post : DataViewSlots} {c backing : Cell} {b : BufferSlots} {p : Payload}
  {id j : Nat} {args : List Value} {k : ViewElement} {wr le : Bool}
  {value : Option Numeric} {err : Abrupt} {reason : Fault}

def scalar (wr : Bool) (k : ViewElement) := if wr then DataViewMethod.set k else .get k

def flag (r : Realm) (wr : Bool) (k : ViewElement) (args : List Value) :=
  (endian k args (if wr then 2 else 1)).toBoolean r.options.web

def operand (δ : Dispatch) (r : Realm) (wr : Bool) (k : ViewElement) (args : List Value) :
    Effect (Option Numeric) :=
  if wr then followed (convert δ r k (argument args 1)) fun num => success (some num)
  else success none

def transfer (δ : Dispatch) (v : DataViewSlots) (k : ViewElement)
    (value : Option Numeric) (le : Bool) (pos : Nat) : Effect Value :=
  match value with
  | none => followed (run δ (getValueFromBuffer v.buffer pos k.type false .unordered (some le)))
      fun num => success (typedValue num)
  | some num => followed (run δ (setValueInBuffer v.buffer pos k.type num false .unordered (some le)))
      fun _ => success .undefined

def resume (δ : Dispatch) (o : ObjectId) (v : DataViewSlots) (k : ViewElement) (j : Nat)
    (value : Option Numeric) (le : Bool) : Effect Value :=
  followed (snapshot δ o .unordered) fun w => address w j k (transfer δ v k value le)

private theorem distribute (w : DataViewWitness) (use : Nat → Effect α) (g : α → Effect β) :
    followed (address w j k use) g = address w j k fun pos => followed (use pos) g := by
  unfold address
  split
  · split
    · rfl
    · exact followed_failure _ _
  · exact followed_failure _ _

/-- Both reads and writes share this order. The optional converted number
is absent for reads. The witness is always taken on the heap left by
the argument conversions. -/
theorem staged (live : h.objects o = some c) (slot : c.dataView = some v) :
    method δ r (scalar wr k) (.object o) args h =
    (followed (coercion δ (toIndex r.options (argument args 0))) fun j =>
      followed (operand δ r wr k args) fun value =>
        resume δ o v k j value (flag r wr k args)) h := by
  cases wr with
  | false =>
    simp only [scalar,Bool.false_eq_true,ite_false,method,fetch,operand,followed_success]
    rw [branded_eq live slot]
    rfl
  | true =>
    simp only [scalar,ite_true,method,store,branded,operand,followed_assoc,followed_success,distribute]
    have haveSlots : slots o h = success v h := by rw [slots_eq live,slot]
    rw [followed_exact haveSlots]
    rfl

theorem scalar_iff (live : h.objects o = some c) (slot : c.dataView = some v) :
    Runs δ h (dataViewMethod r (scalar wr k) (.object o) args) final out ↔
      (∃ e, coercion δ (toIndex r.options (argument args 0)) h final (.error e) ∧ out = .error e) ∨
      ∃ mid j, coercion δ (toIndex r.options (argument args 0)) h mid (.ok j) ∧
        ((∃ e, operand δ r wr k args mid final (.error e) ∧ out = .error e) ∨
         ∃ last value, operand δ r wr k args mid last (.ok value) ∧
           resume δ o v k j value (flag r wr k args) last final out) := by
  change run δ _ _ _ _ ↔ _
  rw [run_method,staged live slot]
  simp only [followed]
  grind

theorem local_exact (live : h.objects o = some c) (slot : c.dataView = some post)
    (found : h.objects post.buffer = some backing) (data : backing.buffer = some b)
    (plain : b.growable = false) :
    resume δ o v k j value le h =
    address ⟨o,post,cache b⟩ j k (transfer δ v k value le) h := by
  rw [resume,followed_exact (snapshot_local live slot found data plain)]

theorem address_error {w : DataViewWitness} (bad : checkedViewIndex w j k.type = .error reason)
    (use : Nat → Effect α) : address w j k use = failure reason := by
  unfold checkedViewIndex at bad
  unfold address
  split at bad <;> rename_i bound
  · rw [dite_eq_left bound]
    split at bad
    · rename_i gt; rw [ite_eq_right (Nat.not_le.mpr gt)]; cases bad; rfl
    · contradiction
  · rw [dite_eq_right bound]; cases bad; rfl

theorem local_error (live : h.objects o = some c) (slot : c.dataView = some post)
    (found : h.objects post.buffer = some backing) (data : backing.buffer = some b)
    (plain : b.growable = false)
    (bad : checkedViewIndex ⟨o,post,cache b⟩ j k.type = .error reason) :
    resume δ o v k j value le h = failure reason h := by
  rw [local_exact live slot found data plain,address_error (k := k) bad]

theorem grow_iff (live : h.objects o = some c) (slot : c.dataView = some post)
    (available : p.Available h post.buffer) (grow : p.lengthBlock = some id) :
    resume δ o v k j value le h z out ↔
      ∃ bs : Bytes, bs.length = 8 ∧
        address ⟨o,post,some (Buffer.unpack (Buffer.endian δ.host.agent.littleEndian bs))⟩
          j k (transfer δ v k value le) (emit h [lengthRead id .unordered bs]) z out := by
  simp only [resume,followed,snapshot_grow live slot available grow]
  constructor
  · rintro (⟨_,_,⟨bs,width,rfl,eq⟩,go⟩|⟨_,⟨_,_,_,bad⟩,_⟩)
    · cases eq; exact ⟨bs,width,go⟩
    · contradiction
  · rintro ⟨_,width,go⟩; exact .inl ⟨_,_,⟨_,width,rfl,rfl⟩,go⟩

theorem grow_fault {bs : Bytes} (live : h.objects o = some c) (slot : c.dataView = some post)
    (available : p.Available h post.buffer) (grow : p.lengthBlock = some id)
    (width : bs.length = 8)
    (bad : checkedViewIndex ⟨o,post,some (Buffer.unpack (Buffer.endian δ.host.agent.littleEndian bs))⟩
      j k.type = .error reason) :
    resume δ o v k j value le h (emit h [lengthRead id .unordered bs]) (.error (.fault reason)) := by
  apply (grow_iff live slot available grow).mpr
  refine ⟨_,width,?_⟩
  rw [address_error (k := k) bad]
  exact ⟨rfl,rfl⟩

end Ecma262.Runtime.ViewValues
