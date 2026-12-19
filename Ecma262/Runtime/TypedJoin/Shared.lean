module

public import Ecma262.Runtime.TypedJoin.Methods
public import Ecma262.Runtime.ViewConstructorsWitness

@[expose] public section

namespace Ecma262.Runtime.TypedJoin
open StandardObjects ReferenceRecords WeakConstructors TypedConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r base : Realm} {h mid z : Heap} {o fn : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv sep : Value} {args : List Value} {k : Key} {label name : JSString}
  {op : TypedMethod} {sem : Effect Value} {c backing : Cell}
  {v : TypedArraySlots} {w : TypedWitness} {b : BufferSlots} {n i : Nat}
local notation "dispatch" => ecmaDispatch base opts host policy

open Sharing Memory
variable {msg : Payload} {block : Nat} {order : Order}

/-- Each witness samples the growable buffer size with its own memory
order. The returned bytes are constrained later by the memory model. -/
theorem sample_shared (found : h.objects o = some c) (slot : c.typedArray = some v)
    (available : msg.Available h v.buffer) (grow : msg.lengthBlock = some block) :
    run δ (makeTypedArrayWithBufferWitnessRecord o order) h z out ↔
      ∃ bs : Bytes, bs.length = 8 ∧ z = DataBlocks.emit h [lengthRead block order bs] ∧
        out = .ok ⟨o,v,some (Buffer.unpack (Buffer.endian δ.host.agent.littleEndian bs))⟩ := by
  obtain ⟨_,seen,prop⟩ := available.2
  simp only [run,makeTypedArrayWithBufferWitnessRecord,typedArraySlots,Bind.bind,
    Program.bind_assoc,CollectionKeys.Methods.read_at found,slot]
  change Runs δ h (Program.bind (bufferSlots v.buffer) _) z out ↔ _
  rw [BufferConstructors.read_slots seen prop]
  simp only [msg.shared.2.1,Bool.false_eq_true,ite_false,Conventions.question_iff,
    Payload.growable available grow,pure]
  constructor
  · rintro (⟨_,_,⟨bs,len,rfl,eq⟩,rfl,rfl⟩|⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    exact ⟨bs,len,rfl,rfl⟩
  · rintro ⟨bs,len,rfl,rfl⟩
    exact .inl ⟨_,_,⟨bs,len,rfl,rfl⟩,.done⟩

theorem metric_shared (found : h.objects o = some c) (slot : c.typedArray = some v)
    (available : msg.Available h v.buffer) (grow : msg.lengthBlock = some block) (field : Metric) :
    measure δ (.object o) field h z out ↔
      ∃ bs : Bytes, bs.length = 8 ∧ z = DataBlocks.emit h [lengthRead block .sc bs] ∧
        out = .ok (field.value ⟨o,v,some (Buffer.unpack (Buffer.endian δ.host.agent.littleEndian bs))⟩) := by
  rw [measure,inspected found,slot]
  simp only [followed,success,sample_shared found slot available grow]
  constructor
  · rintro (⟨_,_,⟨bs,len,rfl,eq⟩,rfl,rfl⟩|⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    exact ⟨bs,len,rfl,rfl⟩
  · rintro ⟨bs,len,rfl,rfl⟩
    exact .inl ⟨_,_,⟨bs,len,rfl,rfl⟩,rfl,rfl⟩

/-- The public read emits exactly one seq-cst length read. Context
restoration preserves this event, including when the result is +0. -/
theorem public_shared (ins : Abstract r h) (found : h.objects o = some c) (slot : c.typedArray = some v)
    (available : msg.Available h v.buffer) (grow : msg.lengthBlock = some block) (field : Metric) :
    Runs dispatch h (access r (.str field.label) (.object o)) z out ↔
      ∃ bs : Bytes, bs.length = 8 ∧ z = DataBlocks.emit h [lengthRead block .sc bs] ∧
        out = .ok (field.value ⟨o,v,some (Buffer.unpack (Buffer.endian host.agent.littleEndian bs))⟩) := by
  obtain ⟨fn,_,_,_,call⟩ := public_measure (base := base) (opts := opts) (host := host)
    (policy := policy) ins (.object o) field
  rw [call]
  cases out with
  | error e => simp [ArrayPublic.observe,metric_shared (h := enter h r fn) found slot available grow]
  | ok x =>
    simp only [ArrayPublic.observe,metric_shared (h := enter h r fn) found slot available grow]
    constructor
    · rintro ⟨_,⟨bs,len,rfl,eq⟩,rfl⟩
      exact ⟨bs,len,rfl,eq⟩
    · rintro ⟨bs,len,rfl,eq⟩
      exact ⟨_,⟨bs,len,rfl,eq⟩,rfl⟩

end Ecma262.Runtime.TypedJoin
