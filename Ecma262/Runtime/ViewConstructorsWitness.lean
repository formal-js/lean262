module

public import Ecma262.Runtime.ViewConstructorsDispatch

@[expose] public section

namespace Ecma262.Runtime.ViewConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open Sharing Memory BufferConstructors
open CollectionKeys.Methods (read_at write_at)
open EnvironmentRecords (required_iff no_required finish_iff)
variable {δ : Dispatch} {r : Realm} {h mid base final : Heap} {o p buf nt : ObjectId}
  {c backing : Cell} {b : BufferSlots} {v : DataViewSlots} {w : DataViewWitness}
  {order : Memory.Order} {n j start len : Nat} {limit : Option Nat}

theorem read_view (found : h.objects o = some c) (slot : c.dataView = some v)
    {k : DataViewSlots → Program α} :
    Runs δ h (Program.bind (dataViewSlots o) k) final out ↔ Runs δ h (k v) final out := by
  simp only [dataViewSlots,Bind.bind,Program.bind_assoc,read_at found,slot]
  rfl

theorem slots_frame (run : Runs δ h (bufferSlots buf) final (.ok b)) :
    final = h ∧ ∃ c, h.objects buf = some c ∧ c.buffer = some b := by
  cases run with
  | step cmd tail =>
    obtain ⟨cell,found,rfl,rfl⟩ := local_step cmd
    change Runs _ _ (required _) _ _ at tail
    obtain ⟨_,yes,rfl,eq⟩ := EnvironmentRecords.issued tail
    cases eq
    exact ⟨rfl,_,found,yes⟩

/-- Even on a shared length observation, the only heap effect is
appending the read to the event list. -/
theorem length_frame (run : Runs δ h (arrayBufferByteLength buf order) final (.ok n)) :
    final.objects = h.objects ∧ (final = h ∨
      ∃ i bytes, bytes.length = 8 ∧ final = DataBlocks.emit h [lengthRead i order bytes]) := by
  obtain ⟨_,slots,get,rest⟩ := Allocation.split run
  obtain ⟨rfl,_⟩ := slots_frame get
  change Runs _ _ (if slots.growable then _ else _) _ _ at rest
  split at rest
  · obtain ⟨_,block,resolve,tail⟩ := Allocation.split rest
    obtain ⟨_,_,rfl,_⟩ := EnvironmentRecords.issued resolve
    obtain ⟨_,bytes,raw,tail⟩ := Allocation.split tail
    cases block with
    | packed block =>
      obtain ⟨xs,rfl⟩ := LocalBytes.represented block
      exact False.elim (no_required raw)
    | shared i size =>
      change Runs _ _ (Program.bind (DataBlocks.rangeTest (.shared i size) 0 8)
        (fun _ => Program.issue (.recordRead ⟨i,0,8⟩ (isSeqCst order) (isSeqCst order)))) _ _ at raw
      unfold DataBlocks.rangeTest at raw
      split at raw
      · obtain ⟨_,_,bad,_⟩ := Allocation.split raw
        exact False.elim (no_required bad)
      cases raw with
      | step cmd done =>
        obtain ⟨bs,width,rfl,rfl⟩ := DataBlocks.evidence cmd
        cases done
        cases tail with
        | step agent stop =>
          obtain ⟨rfl,rfl⟩ := local_step agent
          change Runs _ _ (decodeLength bytes _) _ _ at stop
          rw [decode bytes _ width] at stop
          cases stop
          exact ⟨rfl,.inr ⟨i,bytes,width,rfl⟩⟩
  · split at rest
    · exact False.elim (no_required rest)
    cases rest
    exact ⟨rfl,.inl rfl⟩

def Observe (δ : Dispatch) (h : Heap) (v : DataViewSlots) (b : BufferSlots) (order : Order)
    (final : Heap) (cached : Option Nat) : Prop :=
  if b.detached then final = h ∧ cached = none
  else ∃ n, Runs δ h (arrayBufferByteLength v.buffer order) final (.ok n) ∧ cached = some n

theorem witness_iff (found : h.objects o = some c) (slot : c.dataView = some v)
    (seen : h.objects v.buffer = some backing) (data : backing.buffer = some b) :
    Runs δ h (makeDataViewWithBufferWitnessRecord o order) final (.ok w) ↔
      ∃ cached, Observe δ h v b order final cached ∧ w = ⟨o,v,cached⟩ := by
  unfold makeDataViewWithBufferWitnessRecord
  simp only [Bind.bind]
  rw [read_view found slot,read_slots seen data]
  unfold Observe
  cases off : b.detached with
  | true =>
    constructor
    · intro run; cases run; exact ⟨_,⟨rfl,rfl⟩,rfl⟩
    · rintro ⟨_,success,rfl⟩; obtain ⟨rfl,rfl⟩ := success; exact .done
  | false =>
    constructor
    · intro run
      obtain ⟨_,_,read,done⟩ := Allocation.split run
      cases done
      exact ⟨_,⟨_,read,rfl⟩,rfl⟩
    · rintro ⟨_,success,rfl⟩
      obtain ⟨_,read,rfl⟩ := success
      exact read.bind_normal .done

def cache (b : BufferSlots) := if b.detached then none else some b.byteLength

theorem local_witness (found : h.objects o = some c) (slot : c.dataView = some v)
    (seen : h.objects v.buffer = some backing) (data : backing.buffer = some b)
    (plain : b.growable = false) :
    Runs δ h (makeDataViewWithBufferWitnessRecord o order) h (.ok ⟨o,v,cache b⟩) := by
  refine (witness_iff found slot seen data).mpr ⟨_,?_,rfl⟩
  unfold Observe cache
  cases off : b.detached with
  | true => exact ⟨rfl,rfl⟩
  | false =>
    refine ⟨b.byteLength,?_,rfl⟩
    simp only [arrayBufferByteLength,Bind.bind]
    rw [read_slots seen data,plain,ite_eq_right (by decide),off]
    exact .done

theorem shared_witness {msg : Payload} {i : Nat}
    (found : h.objects o = some c) (slot : c.dataView = some v)
    (available : msg.Available h v.buffer) (grow : msg.lengthBlock = some i) :
    Runs δ h (makeDataViewWithBufferWitnessRecord o order) final (.ok w) ↔
    ∃ bs : Bytes, bs.length = 8 ∧ final = DataBlocks.emit h [lengthRead i order bs] ∧
      w = ⟨o,v,some (Buffer.unpack (Buffer.endian δ.host.agent.littleEndian bs))⟩ := by
  obtain ⟨backing,seen,data⟩ := available.2
  rw [witness_iff found slot seen data]
  simp only [Observe,msg.shared.2.1,Bool.false_eq_true,ite_false,Payload.growable available grow]
  constructor
  · rintro ⟨_,⟨_,⟨bs,len,rfl,eq⟩,rfl⟩,rfl⟩
    cases eq
    exact ⟨bs,len,rfl,rfl⟩
  · rintro ⟨bs,len,rfl,rfl⟩
    exact ⟨_,⟨_,⟨bs,len,rfl,rfl⟩,rfl⟩,rfl⟩

end Ecma262.Runtime.ViewConstructors
