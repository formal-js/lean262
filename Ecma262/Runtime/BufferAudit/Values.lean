module

public import Ecma262.Runtime.BufferAudit.Fields
public import Ecma262.Runtime.Sharing.Length

@[expose] public section

namespace Ecma262.Runtime.BufferAudit
open StandardObjects ReferenceRecords BufferConstructors WeakConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h z : Heap} {δ : Dispatch} {args : List Value}
    {o fn : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {recv v : Value} {access : SharedAccess}
    {c : Cell} {b : BufferSlots} {shared : Bool}
local notation "dispatch" => ecmaDispatch initial opts host policy

namespace Field
open Memory Sharing

theorem local_values (found : h.objects o = some c) (slot : c.buffer = some b)
    (kind : b.isShared = false) :
    (query δ (.object o) (.bytes false) h z out ↔
      success (.number (if b.detached then .zero else .ofInt b.byteLength)) h z out) ∧
    (query δ (.object o) (.maximum false) h z out ↔
      success (.number (.ofInt (maxByteLengthValue b))) h z out) ∧
    (query δ (.object o) .detached h z out ↔ success (.boolean b.detached) h z out) ∧
    (query δ (.object o) .resizable h z out ↔ success (.boolean (!b.fixed)) h z out) := by
  refine ⟨?_,accepts found slot (k := .maximum false) kind,accepts found slot (k := .detached) kind,
    accepts found slot (k := .resizable) kind⟩
  rw [accepts (k := .bytes false) found slot kind]
  cases a : b.detached <;> simp only [read,a,ite_true,Bool.false_eq_true,ite_false]

theorem detached_resizable (found : h.objects o = some c) (slot : c.buffer = some b)
    (gone : b.data = none) (cap : b.maxByteLength = some n) :
    (query δ (.object o) (.bytes false) h z out ↔ success (.number .zero) h z out) ∧
    (query δ (.object o) (.maximum false) h z out ↔ success (.number .zero) h z out) ∧
    (query δ (.object o) .detached h z out ↔ success (.boolean true) h z out) ∧
    (query δ (.object o) .resizable h z out ↔ success (.boolean true) h z out) := by
  have kind : b.isShared = false := by simp [BufferSlots.isShared,gone]
  obtain ⟨bytes,maximum,off,resize⟩ := local_values (δ := δ) (z := z) (out := out) found slot kind
  rw [bytes,maximum,off,resize]
  simp only [BufferSlots.detached,BufferSlots.fixed,maxByteLengthValue,gone,cap,
    Option.isNone_none,Option.isNone_some,Bool.not_false,ite_true,and_true,true_and]
  exact Iff.rfl

variable {msg : Payload} {block : Nat}
theorem limits (ok : msg.Available h o) :
    (query δ (.object o) (.maximum true) h z out ↔
      success (.number (.ofInt msg.capacity)) h z out) ∧
    (query δ (.object o) .growable h z out ↔
      success (.boolean msg.lengthBlock.isSome) h z out) := by
  obtain ⟨_,found,slot⟩ := ok.2
  rw [accepts (k := .maximum true) found slot msg.shared.1,
      accepts (k := .growable) found slot msg.shared.1]
  unfold Payload.slots
  cases msg.lengthBlock <;> exact ⟨Iff.rfl,Iff.rfl⟩

theorem fixed (ok : msg.Available h o) (no : msg.lengthBlock = none) :
    query δ (.object o) (.bytes true) h z out ↔
      success (.number (.ofInt msg.capacity)) h z out := by
  obtain ⟨_,found,slot⟩ := ok.2
  rw [accepts (k := .bytes true) found slot msg.shared.1]
  have step : TemplateAudit.Exact δ h (arrayBufferByteLength o .sc) h msg.capacity := by
    intro m result
    simp only [arrayBufferByteLength,Bind.bind,read_slots found slot,msg.shared.2.2.1,no,
      Option.isSome_none,msg.shared.2.1,Bool.false_eq_true,ite_false]
    unfold Payload.slots
    rw [no]
    exact EnvironmentRecords.finish_iff
  unfold TemplateAudit.Exact at step
  simp [read,msg.shared.2.1,followed,run,step,success]
  grind

/-- Only the growable byteLength getter records a read of the eight-byte
length block. Validity of the result's source bytes is a global condition. -/
theorem sample (ok : msg.Available h o) (blockId : msg.lengthBlock = some block) :
    query δ (.object o) (.bytes true) h z out ↔
      ∃ bs : Bytes, bs.length = 8 ∧ z = DataBlocks.emit h [lengthRead block .sc bs] ∧
        out = .ok (.number (.ofInt (Buffer.unpack (Buffer.endian δ.host.agent.littleEndian bs)))) := by
  obtain ⟨_,found,slot⟩ := ok.2
  rw [accepts (k := .bytes true) found slot msg.shared.1]
  simp only [read,msg.shared.2.1,Bool.false_eq_true,ite_false,ite_true,followed,run,
    Payload.growable ok blockId,success]
  constructor
  · rintro (⟨_,_,⟨bs,len,rfl,eq⟩,rfl,rfl⟩|⟨_,⟨_,_,_,eq⟩,_⟩)
    · cases eq
      exact ⟨bs,len,rfl,rfl⟩
    · contradiction
  · rintro ⟨bs,len,rfl,rfl⟩
    exact .inl ⟨_,_,⟨bs,len,rfl,rfl⟩,rfl,rfl⟩

end Field
end Ecma262.Runtime.BufferAudit
