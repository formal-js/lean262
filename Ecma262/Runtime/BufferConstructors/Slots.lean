module

public import Ecma262.Runtime.BufferConstructors.Creation

@[expose] public section

namespace Ecma262.Runtime.BufferConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 220000
set_option exponentiation.threshold 2200
open Sharing
open CollectionKeys.Methods (read_at write_at)
open EnvironmentRecords (required_iff no_required finish_iff)
variable {δ : Dispatch} {r : Realm} {h mid base final : Heap} {o p nt : ObjectId}
  {c : Cell} {b : BufferSlots} {n cap i d : Nat} {limit : Option Nat}
variable {shared : Bool}

theorem read_slots (found : h.objects o = some c) (slot : c.buffer = some b)
    {k : BufferSlots → Program α} :
    Runs δ h (Program.bind (bufferSlots o) k) final out ↔ Runs δ h (k b) final out := by
  unfold bufferSlots
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc,
    read_at found,slot,required_iff]
  simp

theorem write_slots (found : h.objects o = some c) (b : BufferSlots)
    {k : Unit → Program α} :
    Runs δ h (Program.bind (setBufferSlots o b) k) final out ↔
      Runs δ (h.set o {c with buffer := some b}) (k ()) final out := by
  unfold setBufferSlots
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,
      Program.bind_assoc,read_at found,write_at found]

theorem receiver (found : h.objects o = some c) (slot : c.buffer = some b)
    (kind : b.isShared = shared) {k : ObjectId × BufferSlots → Program α} :
    Runs δ h (Program.bind (arrayBufferReceiver (.object o) shared) k) final out ↔
      Runs δ h (k (o,b)) final out := by
  constructor
  · intro run
    cases run with
    | step read tail =>
      obtain ⟨cell,seen,rfl,rfl⟩ := local_step read
      cases Option.some.inj (seen.symm.trans found)
      simp only [Program.bind,slot,kind,beq_self_eq_true] at tail
      exact tail
  · intro run
    refine .step (.read found) ?_
    simp only [Program.bind,slot,kind,beq_self_eq_true]
    exact run

theorem Record.prototype_not_instance {access : SharedAccess} (installed : Record r h shared access) :
    Runs δ h (arrayBufferReceiver (.object (proto shared r)) shared) h (.error (.fault .typeError)) := by
  obtain ⟨_,found,_,_,_,no,_⟩ := installed.ordinary
  refine .step (.read found) ?_
  simp only [Program.bind,no]
  exact .done

theorem wrong_brand (found : h.objects o = some c) (slot : c.buffer = some b)
    (other : b.isShared ≠ shared) :
    Runs δ h (arrayBufferReceiver (.object o) shared) h (.error (.fault .typeError)) := by
  refine .step (.read found) ?_
  simp only [Program.bind,slot,beq_iff_eq,other,ite_false]
  exact .done

/-- The empty sentinel is distinct even from an explicitly supplied
undefined value. For two present keys the comparison is SameValue. -/
theorem key_rule (expected supplied : Option Value) :
    detachKeyMatches expected supplied = true ↔
      (expected = none ∧ supplied = none) ∨
      ∃ x y, expected = some x ∧ supplied = some y ∧ Value.sameValue y x = true := by
  cases expected <;> cases supplied <;> simp [detachKeyMatches,Value.sameValue,eq_comm]

theorem detached (b : BufferSlots) :
    (detachedSlots b).detached = true ∧ (detachedSlots b).data = none ∧
    (detachedSlots b).byteLength = 0 ∧ (detachedSlots b).maxByteLength = b.maxByteLength ∧
    (detachedSlots b).detachKey = b.detachKey := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem detach_iff (found : h.objects o = some c) (slot : c.buffer = some b)
    (kind : b.isShared = false) (supplied : Option Value) :
    Runs δ h (detachArrayBuffer o supplied) final out ↔
      if detachKeyMatches b.detachKey supplied then
        final = h.set o {c with buffer := some (detachedSlots b)} ∧ out = .ok ()
      else final = h ∧ out = .error (.fault .typeError) := by
  unfold detachArrayBuffer
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,read_slots found slot,kind]
  cases yes : detachKeyMatches b.detachKey supplied
  · exact finish_iff
  · constructor
    · intro ran
      cases ran with
      | step cmd tail =>
        obtain ⟨_,live,rfl,rfl⟩ := local_step cmd
        cases Option.some.inj (found.symm.trans live)
        cases tail with
        | step store done =>
          obtain ⟨rfl,rfl⟩ := local_step store
          cases done
          exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact .step (.read found) (.step (.write found) .done)

theorem no_shared_detach (found : h.objects o = some c) (slot : c.buffer = some b)
    (kind : b.isShared = true) (supplied : Option Value) :
    ¬ Runs δ h (detachArrayBuffer o supplied) final out := by
  unfold detachArrayBuffer
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,read_slots found slot,kind]
  exact no_required

/-- The abstract byte operations have an attached-buffer precondition.
Violation cannot be used to derive a normal or abrupt abstract result.
The caller-facing checks, for example resize, produce actual exceptions. -/
theorem missing_data (found : h.objects o = some c) (slot : c.buffer = some b)
    (off : b.data = none) (k : DataBlock → Program α) :
    ¬ Runs δ h (Program.bind (bufferSlots o) (fun s => Program.bind (required s.data) k))
      final out := by
  rw [read_slots found slot,off,required_iff]
  simp

theorem no_read (found : h.objects o = some c) (slot : c.buffer = some b)
    (off : b.data = none) (t : Buffer.Element) (typed : Bool) (order : Memory.Order)
    (endian : Option Bool) :
    ¬ Runs δ h (getValueFromBuffer o i t typed order endian) final out := by
  unfold getValueFromBuffer
  simp only [Bind.bind]
  rw [read_slots found slot,off,required_iff]
  simp

theorem no_write (found : h.objects o = some c) (slot : c.buffer = some b)
    (off : b.data = none) (t : Buffer.Element) (v : Numeric)
    (typed : Bool) (order : Memory.Order) (endian : Option Bool) :
    ¬ Runs δ h (setValueInBuffer o i t v typed order endian) final out := by
  unfold setValueInBuffer
  simp only [Bind.bind]
  rw [read_slots found slot,off,required_iff]
  simp

theorem no_modify (found : h.objects o = some c) (slot : c.buffer = some b)
    (off : b.data = none) (t : Buffer.Element) (v : Numeric) (op : ModifyBytes) :
    ¬ Runs δ h (getModifySetValueInBuffer o i t v op) final out := by
  unfold getModifySetValueInBuffer
  simp only [Bind.bind]
  rw [read_slots found slot,off,required_iff]
  simp

theorem public_maximum (found : h.objects o = some c) (slot : c.buffer = some b)
    (r : Realm) (args : List Value) :
    Runs δ h (arrayBufferMethod r (.maxByteLength b.isShared) (.object o) args) h
      (.ok (.number (Number.ofInt (maxByteLengthValue b)))) := by
  apply (receiver (k := fun pair => Program.done (Value.number
    (Number.ofInt (maxByteLengthValue pair.2)))) found slot rfl).mpr
  exact .done

theorem public_state (found : h.objects o = some c) (slot : c.buffer = some b)
    (kind : b.isShared = false) (r : Realm) (args : List Value) :
    let call := fun op => arrayBufferMethod r op (.object o) args
    Runs δ h (call (.byteLength false)) h
      (.ok (.number (if b.detached then Number.zero else Number.ofInt b.byteLength))) ∧
    Runs δ h (call .detached) h (.ok (.boolean b.detached)) ∧
    Runs δ h (call .resizable) h (.ok (.boolean b.maxByteLength.isSome)) := by
  refine ⟨?_,?_,?_⟩ <;> apply (receiver found slot kind).mpr
  · simp only [Bool.false_eq_true,ite_false]
    split <;> exact .done
  · exact .done
  · simp only [BufferSlots.fixed]
    cases b.maxByteLength <;> exact .done

theorem shared_state (found : h.objects o = some c) (slot : c.buffer = some b)
    (kind : b.isShared = true) (r : Realm) (args : List Value) :
    Runs δ h (arrayBufferMethod r .growable (.object o) args) h
      (.ok (.boolean b.maxByteLength.isSome)) := by
  apply (receiver found slot kind).mpr
  simp only [BufferSlots.fixed]
  cases b.maxByteLength <;> exact .done

theorem fixed_reject (found : h.objects o = some c) (slot : c.buffer = some b)
    (fixed : b.maxByteLength = none) (r : Realm) (v : Value) :
    Runs δ h (if b.isShared then growSharedArrayBuffer r (.object o) v
      else resizeArrayBuffer r (.object o) v) h (.error (.fault .typeError)) := by
  cases kind : b.isShared <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    apply (receiver found slot kind).mpr <;> simp only [fixed] <;> exact .done

end Ecma262.Runtime.BufferConstructors
