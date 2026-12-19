module

public import Ecma262.Runtime.TypedSet.Steps

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedSet
open ReferenceRecords OperatorsAudit Buffer Memory
open DataBlocks (emit rangeTest)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {o : ObjectId} {i : Nat} {t : Element} {v : Numeric}

private def agentInfo (δ : Dispatch) (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _,.agent,out => f = h ∧ out = .ok δ.host.agent
  | _,_,_ => True

private theorem agentStep {h f : Heap} {cmd : Command α} {out : Outcome α}
    (step : Executes δ h cmd f out) : agentInfo δ h f cmd out := by
  cases step <;> try exact True.intro
  exact ⟨rfl,rfl⟩

theorem run_agent : run δ agentSettings = success δ.host.agent := by
  funext h f out
  apply propext
  exact ⟨fun go => agentStep (HostLayer.issue_iff.mp go),by rintro ⟨rfl,rfl⟩; exact .step .agent .done⟩

theorem run_endian : run δ agentLittleEndian = success δ.host.agent.littleEndian := by
  simp only [agentLittleEndian,Bind.bind,pure,run_bind,run_agent,run_done,followed_success]

def range (block : DataBlock) (i size : Nat) : Effect Unit :=
  if i + size > block.size then unavailable else success ()

theorem run_range (block : DataBlock) (i size : Nat) :
    run δ (rangeTest block i size) = range block i size := by
  unfold rangeTest range
  split
  · exact run_missing
  · exact run_done _

def sharedRead (id i : Nat) (t : Element) : Effect Bytes := fun h f out =>
  ∃ bs : Bytes, bs.length = t.size ∧ f = emit h [⟨.read ⟨id,i,t.size⟩ false (t.noTear false),bs⟩] ∧
    out = .ok bs

def sharedWrite (id i : Nat) (t : Element) (bs : Bytes) : Effect Unit := fun h f out =>
  bs.length = t.size ∧ f = emit h [⟨.write ⟨id,i,t.size⟩ .unordered (t.noTear false) bs,[]⟩] ∧
    out = .ok ()

theorem run_shared_read (id i : Nat) (t : Element) :
    run δ (.issue (.recordRead ⟨id,i,t.size⟩ false (t.noTear false))) = sharedRead id i t := by
  funext h f out
  apply propext
  exact ⟨fun go => DataBlocks.evidence (HostLayer.issue_iff.mp go),
    by rintro ⟨_,len,rfl,rfl⟩; exact .step (.recordRead len) .done⟩

theorem run_shared_write (id i : Nat) (t : Element) (bs : Bytes) :
    run δ (.issue (.recordWrite ⟨id,i,t.size⟩ .unordered (t.noTear false) bs)) =
      sharedWrite id i t bs := by
  funext h f out
  apply propext
  exact ⟨fun go => DataBlocks.evidence (HostLayer.issue_iff.mp go),
    by rintro ⟨len,rfl,rfl⟩; exact .step (.recordWrite len) .done⟩

def bytesAt (i : Nat) (t : Element) : DataBlock → Effect Bytes
  | .packed xs => success (xs.slice i t.size)
  | .shared id cap => followed (range (.shared id cap) i t.size) fun _ => sharedRead id i t

theorem run_shared_block (id cap i : Nat) (t : Element) :
    run δ (getRawBytesFromSharedBlock (.shared id cap) i t true .unordered) =
      bytesAt i t (.shared id cap) := by
  change run δ (Program.bind (rangeTest (.shared id cap) i t.size)
    (fun _ => .issue (.recordRead ⟨id,i,t.size⟩ false (t.noTear false)))) = _
  rw [run_bind,run_range]
  exact congrArg (followed _) (funext fun _ => run_shared_read id i t)

def decode (δ : Dispatch) (t : Element) (bs : Bytes) : Effect Numeric :=
  if len : bs.length = t.size then success (rawBytesToNumeric t bs δ.host.agent.littleEndian len)
  else unavailable

theorem run_decode (t : Element) (bs : Bytes) :
    run δ (decodeElement t bs δ.host.agent.littleEndian) = decode δ t bs := by
  unfold decodeElement decode
  split
  · exact run_done _
  · exact run_missing

def encode (δ : Dispatch) (t : Element) : Numeric → Effect Bytes
  | .bigint z => if h : t.big = true then
      success (numericToRawBytes δ.host.agent.nan 0 t (.bigint z) δ.host.agent.littleEndian h)
    else unavailable
  | .number x => if h : t.big = false then
      success (numericToRawBytes δ.host.agent.nan 0 t (.number x) δ.host.agent.littleEndian h)
    else unavailable

theorem run_encode (t : Element) (v : Numeric) :
    run δ (encodeElement δ.host.agent t v δ.host.agent.littleEndian) = encode δ t v := by
  cases v <;> simp only [encodeElement,encode] <;> split <;> first | exact run_done _ | exact run_missing

/-- All accesses in the transfer itself are typed and unordered.
A shared read records the actual bytes supplied by the candidate
execution before numeric decoding uses the agent's own endianness. -/
def load (δ : Dispatch) (o : ObjectId) (i : Nat) (t : Element) : Effect Numeric :=
  followed (buffer o) fun slots =>
  followed (need slots.data) fun data =>
  followed (bytesAt i t data) (decode δ t)

theorem run_load : run δ (getValueFromBuffer o i t true .unordered) = load δ o i t := by
  simp only [getValueFromBuffer,load,Bind.bind,pure,run_bind,run_buffer,run_need]
  apply congrArg (followed _)
  funext slots
  apply congrArg (followed _)
  funext data
  cases data <;>
    simp only [run_bind,run_shared_block,run_done,run_endian,followed_success,run_decode,bytesAt]

def save (o : ObjectId) (s : BufferSlots) (i : Nat) (t : Element) (bs : Bytes) :
    DataBlock → Effect Unit
  | .shared id _ => sharedWrite id i t bs
  | .packed xs => followed (objectSlot o) fun c =>
    writeSlot o (Uint8Audit.update c s (replaceBytes xs.view i bs))

def store (δ : Dispatch) (o : ObjectId) (i : Nat) (t : Element) (v : Numeric) : Effect Unit :=
  followed (buffer o) fun slots =>
  followed (need slots.data) fun data =>
  followed (range data i t.size) fun _ =>
  followed (encode δ t v) fun bs => save o slots i t bs data

theorem run_store : run δ (setValueInBuffer o i t v true .unordered) = store δ o i t v := by
  simp only [setValueInBuffer,store,Bind.bind,run_bind,run_buffer,run_need,run_agent,followed_success,
    Option.getD_none,run_encode]
  apply congrArg (followed _)
  funext slots
  apply congrArg (followed _)
  funext data
  rw [←run_range (δ := δ)]
  apply congrArg (followed _)
  funext _
  apply congrArg (followed _)
  funext bs
  cases data with
  | shared id cap => exact run_shared_write id i t bs
  | packed xs =>
    change run δ (Program.bind (Runtime.read o) (fun c => write o
      (Uint8Audit.update c slots (replaceBytes xs.view i bs)))) = _
    simp only [run_bind,run_read,run_write,save]

end Ecma262.Runtime.TypedSet
