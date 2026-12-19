module

public import Ecma262.Runtime.TypedIndex.Public

@[expose] public section

namespace Ecma262.Runtime.TypedIndex
open Collections (IterKind)
open ReferenceRecords
open WeakConstructors (enter)
open TypedConstructors (Abstract)
open TypedPublic (Link publicCall)
open OperatorsAudit (coercion run_coercion followed_assoc)
open ArraySearch (Mode hit miss normalize ascending descending)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o target fn id err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v value search arg : Value} {kind : IterKind}
  {c backing : Cell} {i len n : Nat} {k : Key} {z : Extended}
  {view : TypedArraySlots} {b : BufferSlots} {w : TypedWitness}
local notation "dispatch" => ecmaDispatch initial opts host policy

open Memory Sharing
open CollectionKeys.Methods (read_at)
open BufferConstructors (read_slots)
variable {msg : Payload} {order : Memory.Order} {x : Number}

/-- Shared buffers are sampled with the ordering of the initiating
operation. Decoding is at the agent's endianness. Possible bytes at this
operational level are further constrained by candidate executions. -/
theorem shared_witness (found : h.objects o = some c) (typed : c.typedArray = some view)
    (available : msg.Available h view.buffer) (grow : msg.lengthBlock = some i) :
    witness δ o order h final out ↔
    ∃ bs : Bytes, bs.length = 8 ∧ final = DataBlocks.emit h [lengthRead i order bs] ∧
      out = .ok ⟨o,view,some (Buffer.unpack (Buffer.endian δ.host.agent.littleEndian bs))⟩ := by
  obtain ⟨backing,seen,data⟩ := available.2
  rw [← run_witness]
  simp only [run,makeTypedArrayWithBufferWitnessRecord,typedArraySlots,Bind.bind,
    Program.bind_assoc,read_at found,typed]
  change Runs δ h (Program.bind (bufferSlots view.buffer) _) final out ↔ _
  rw [read_slots seen data]
  simp only [msg.shared.2.1,Bool.false_eq_true,ite_false,Conventions.question_iff,
    Payload.growable available grow]
  constructor
  · rintro (⟨_,_,⟨bs,len,rfl,eq⟩,go⟩|⟨_,⟨_,_,_,eq⟩,_⟩)
    · cases eq; cases go; exact ⟨bs,len,rfl,rfl⟩
    · contradiction
  · rintro ⟨bs,len,rfl,rfl⟩
    exact .inl ⟨_,_,⟨bs,len,rfl,rfl⟩,.done⟩

theorem validate_ok :
    validate δ recv h final (.ok w) ↔
      ∃ o, recv = .object o ∧ witness δ o .sc h final (.ok w) ∧ w.outOfBounds = false := by
  cases recv <;> try simp [validate,ReferenceRecords.failure]
  rw [bounds,followed_ok]
  constructor
  · rintro ⟨m,u,read,tail⟩
    split at tail
    · cases tail.2
    · obtain ⟨rfl,eq⟩ := tail; cases eq
      exact ⟨read,by simp_all⟩
  · rintro ⟨read,good⟩
    exact ⟨_,_,read,by rw [good]; exact ⟨rfl,rfl⟩⟩

theorem bounded (start : validate δ recv h final (.ok w))
    (capacity : ∀ n, w.cached = some n → n < 2^53) : w.length < 2^53 := by
  obtain ⟨_,_,_,ok⟩ := validate_ok.mp start
  rcases w with ⟨o,view,_|n⟩
  · cases ok
  · exact ArrayIteration.checked_bound (o := o) (view := view) (h := h) (final := h)
      (capacity n rfl) (by unfold ArrayIteration.checked; rw [ok]; exact ⟨rfl,rfl⟩)

theorem valid_shared (found : h.objects o = some c) (typed : c.typedArray = some view)
    (available : msg.Available h view.buffer) (grow : msg.lengthBlock = some i)
    (idx : typedIndex x = some n) :
    valid δ o x h final out ↔
      ∃ bs : Bytes, bs.length = 8 ∧ final = DataBlocks.emit h [lengthRead i .unordered bs] ∧
      let capacity := Buffer.unpack (Buffer.endian δ.host.agent.littleEndian bs)
      let w : TypedWitness := ⟨o,view,some capacity⟩
      out = .ok (!w.outOfBounds && n < w.length) := by
  obtain ⟨_,seen,data⟩ := available.2
  rw [← run_valid]
  simp only [run,isValidIntegerIndex,typedArraySlots,Bind.bind,Program.bind_assoc,
    read_at found,typed]
  change Runs δ h (Program.bind (bufferSlots view.buffer) _) final out ↔ _
  rw [read_slots seen data]
  have known := fun m res => shared_witness (δ := δ) (order := .unordered)
    (final := m) (out := res) found typed available grow
  simp only [← run_witness,run] at known
  simp only [msg.shared.2.1,Bool.false_eq_true,ite_false,idx,Conventions.question_iff,known]
  constructor
  · rintro (⟨_,_,⟨bs,len,rfl,eq⟩,go⟩|⟨_,⟨_,_,_,eq⟩,_⟩)
    · cases eq; cases go; exact ⟨bs,len,rfl,rfl⟩
    · contradiction
  · rintro ⟨bs,len,rfl,rfl⟩
    exact .inl ⟨_,_,⟨bs,len,rfl,rfl⟩,.done⟩

end Ecma262.Runtime.TypedIndex
