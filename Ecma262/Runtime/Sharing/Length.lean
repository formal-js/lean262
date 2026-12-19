module

public import Ecma262.Runtime.Sharing.Cluster
public import Ecma262.Runtime.DataBlocks.Local
public import Ecma262.BytesProof.Raw

@[expose] public section

namespace Ecma262.Runtime.Sharing
open Memory Buffer

variable {δ : Dispatch} {h final : Heap} {msg : Payload} {obj : ObjectId}

/-- Any eight bytes are a valid local choice. Coherence and atomicity
constrain the chosen bytes later in a candidate execution. -/
theorem decode (bs : Bytes) (little : Bool) (size : bs.length = 8) :
    decodeLength bs little = .done (unpack (endian little bs)) := by
  change bs.length = Element.u64.size at size
  unfold decodeLength
  rw [dite_eq_left size]
  rfl

theorem encode (little : Bool) {n : Nat} (fits : n < 2^64) :
    encodeLength n little = endian little (pack n 8) := by
  change endian little (pack (BitVec.ofInt 64 n).toNat 8) = _
  rw [BitVec.ofInt_natCast,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]

theorem roundtrip (little : Bool) {n : Nat} (fits : n < 2^64) :
    decodeLength (encodeLength n little) little = .done n := by
  rw [encode little fits,decode _ _ (by rw [endian_length,pack_size]),decode_packed _ _ _ fits]

def lengthRead (i : Nat) (o : Order) (bs : Bytes) : MemoryEntry :=
  ⟨.read ⟨i,0,8⟩ (isSeqCst o) (isSeqCst o),bs⟩

def LocalStep (δ : Dispatch) (h final : Heap) :
    {α : Type} → Command α → Outcome α → Prop
  | _,.read o,out => ∃ c, h.objects o = some c ∧ final = h ∧ out = .ok c
  | _,.write o c,out => final = h.set o c ∧ out = .ok ()
  | _,.agent,out => final = h ∧ out = .ok δ.host.agent
  | _,_,_ => True

theorem local_step {cmd : Command α} (step : Executes δ h cmd final out) :
    LocalStep δ h final cmd out := by
  cases step <;> try exact True.intro
  case read found => exact ⟨_,found,rfl,rfl⟩
  case write => exact ⟨rfl,rfl⟩
  case agent => exact ⟨rfl,rfl⟩

theorem Payload.growable (ok : msg.Available h obj) (grow : msg.lengthBlock = some i)
    (order : Order) :
    Runs δ h (arrayBufferByteLength obj order) final out ↔
      ∃ bs : Bytes, bs.length = 8 ∧ final = DataBlocks.emit h [lengthRead i order bs] ∧
        out = .ok (unpack (endian δ.host.agent.littleEndian bs)) := by
  obtain ⟨_,c,found,eq⟩ := ok
  constructor
  · intro run
    cases run with
    | step readObj tail =>
      obtain ⟨cell,get,rfl,rfl⟩ := local_step readObj
      have same := Option.some.inj (get.symm.trans found)
      subst cell
      simp only [Program.bind,eq] at tail
      cases tail with
      | step slots rest =>
        obtain ⟨rfl,rfl⟩ := DataBlocks.evidence slots
        simp only [Program.bind,Payload.slots,grow] at rest
        cases rest with
        | step block bytes =>
          obtain ⟨rfl,rfl⟩ := DataBlocks.evidence block
          cases bytes with
          | step readBytes agent =>
            obtain ⟨bs,len,rfl,rfl⟩ := DataBlocks.evidence readBytes
            cases agent with
            | step info done =>
              obtain ⟨rfl,rfl⟩ := local_step info
              change Runs _ _ (decodeLength bs _) _ _ at done
              rw [decode bs _ len] at done
              cases done
              exact ⟨bs,len,rfl,rfl⟩
  · rintro ⟨bs,len,rfl,rfl⟩
    refine .step (.read found) ?_
    simp only [Program.bind,eq]
    refine .step .resolve ?_
    simp only [Program.bind,Payload.slots,grow]
    refine .step .resolve (.step (.recordRead (chosen := bs) len) (.step .agent ?_))
    change Runs _ _ (decodeLength bs _) _ _
    rw [decode bs _ len]
    exact .done

end Ecma262.Runtime.Sharing
