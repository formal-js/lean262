module

public import Ecma262.Runtime.AtomicsValidity.Read

@[expose] public section

namespace Ecma262.Runtime.AtomicsValidity
open Memory Buffer AtomicsAudit AtomicModification
open WeakConstructors (enter)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {E : Type} {x : Execution E} {wit : ExecutionWitness x} {platform : Platform}
  {runs : Nat → Option AgentRun} {r initial : Realm} {h mid final : Heap}
  {args : List Value} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {v : Value} {a i : Nat} {region : Region} {payload : Bytes}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- The committed store and its visibility to arbitrary readers.
A later reader can select a strict subregion of the store. -/
def Store (joint : CompletedRuns wit platform runs) (a i : Nat) (region : Region) (payload : Bytes) :=
  ∃ e, At joint a i ⟨.write region .sc true payload,[]⟩ e ∧ x.produced e = payload ∧
    (∀ f p j, (x.event f).reads → (x.event f).region = some p → (x.sources f)[j]? = some e →
      (x.chosen f)[j]? = payload[p.start+j-region.start]?) ∧
    ∀ mo, x.memoryOrder mo → ∃ prior : List E,
      ∀ f, (x.event f).reads → (x.event f).region = some region → mo f e → f ∈ prior

theorem Cut.store {δ : Dispatch} (cut : Cut runs δ final)
    (joint : CompletedRuns wit platform runs)
    (log : final.memoryEvents = h.memoryEvents ++ [⟨.write region .sc true payload,[]⟩]) :
    Store joint δ.host.agentSignifier h.memoryEvents.length region payload := by
  obtain ⟨e,point⟩ := cut.last joint log
  have range : (x.event e).region = some region := by rw [point.entry.1]; rfl
  have out : x.produced e = payload := MemoryStability.produced point.entry
  refine ⟨e,point,out,?_,?_⟩
  · intro f p j read atRegion byte
    rw [Execution.chosen_byte wit.valid.chosenOk read atRegion byte,Execution.atAddress,range,out]
  · intro mo order
    obtain ⟨prior,bound⟩ := order.2.2.2 e (by rw [point.entry.1]; trivial)
      (by rw [point.entry.1]; trivial)
    exact ⟨prior,fun f read same => bound f read ⟨region,same,range⟩⟩

/-- A load without a precondition that the view is shared. All observable
conversions precede the cut used to locate the read. Decoding uses the
cluster's byte order. -/
theorem load (joint : CompletedRuns wit platform runs)
    (installed : Installed r h) (call : Runs dispatch h (publicCall r (.main .load) args) final (.ok v))
    (cut : Cut runs dispatch final) :
    ∃ fn before mid a c buf, Link r h (.main .load) fn ∧
      Runs dispatch (enter h r fn) (validateAtomicAccessOnIntegerTypedArray r
        (argument args 0) (argument args 1)) before (.ok a) ∧
      Runs dispatch before (revalidateAtomicAccess a) mid (.ok ()) ∧
      mid.objects a.view.buffer = some c ∧ c.buffer = some buf ∧
      ∃ (old : Bytes) (width : old.length = a.view.element.size),
        v = typedValue (rawBytesToNumeric a.view.element old platform.littleEndian width) ∧
        ((∃ block cap, buf.data = some (.shared block cap) ∧ a.index + a.view.element.size ≤ cap ∧
          final = {DataBlocks.emit mid [⟨.read ⟨block,a.index,a.view.element.size⟩ true true,old⟩]
            with contexts := h.contexts} ∧
          Only joint host.agentSignifier mid.memoryEvents.length ⟨block,a.index,a.view.element.size⟩ old) ∨
        (∃ xs, buf.data = some (.localBytes xs) ∧ old = (xs.drop a.index).take a.view.element.size ∧
          final = {mid with contexts := h.contexts})) := by
  obtain ⟨fn,link⟩ := installed.methods (.main .load)
  obtain ⟨stop,before,mid,a,_,check,again,obs,rfl,back⟩ := (installed.load link).mp call
  obtain ⟨_,_,old,c,b,⟨width,rfl⟩,data⟩ := obs
  refine ⟨fn,before,mid,a,_,_,link,check,again,c,b,old,width,?_,?_⟩
  · rw [← cut.settings joint]; rfl
  · rcases data with ⟨block,cap,shared,fit,rfl⟩|⟨xs,localData,bytes,rfl⟩
    · exact .inl ⟨_,_,shared,fit,back,cut.only joint (by rw [back]; rfl)⟩
    · exact .inr ⟨_,localData,bytes,back⟩

/-- The value returned by store is the coerced number/BigInt. The actual
writer contributes the encoded (possibly truncated) bytes. -/
theorem store (joint : CompletedRuns wit platform runs)
    (installed : Installed r h) (call : Runs dispatch h (publicCall r (.main .store) args) final (.ok v))
    (cut : Cut runs dispatch final) :
    ∃ fn mid a n c buf, ∃ prep : Prepared dispatch r args (enter h r fn) mid a n,
      let bytes := encoded host.agent prep.compatible
      Link r h (.main .store) fn ∧ v = typedValue n ∧ bytes.length = a.view.element.size ∧
      mid.objects a.view.buffer = some c ∧ c.buffer = some buf ∧
      ((∃ block cap, buf.data = some (.shared block cap) ∧ a.index + a.view.element.size ≤ cap ∧
        final = {DataBlocks.emit mid [⟨.write ⟨block,a.index,a.view.element.size⟩ .sc true bytes,[]⟩]
          with contexts := h.contexts} ∧
        Store joint host.agentSignifier mid.memoryEvents.length ⟨block,a.index,a.view.element.size⟩ bytes) ∨
      (∃ xs, buf.data = some (.localBytes xs) ∧ a.index + a.view.element.size ≤ xs.length ∧
        final = {mid.set a.view.buffer {c with buffer := some {buf with
          data := some (.localBytes (replaceBytes xs a.index bytes))}} with contexts := h.contexts})) := by
  obtain ⟨fn,link⟩ := installed.methods (.main .store)
  obtain ⟨stop,mid,a,n,prep,⟨c,buf,live,slot,data⟩,ret,back⟩ := (installed.store link).mp call
  refine ⟨fn,mid,a,n,c,buf,prep,link,ret,encoded_length prep.compatible,live,slot,?_⟩
  rcases data with ⟨block,cap,shared,fit,rfl⟩|⟨xs,localData,fit,rfl⟩
  · exact .inl ⟨_,_,shared,fit,back,cut.store joint (by rw [back]; rfl)⟩
  · exact .inr ⟨_,localData,fit,back⟩

end Ecma262.Runtime.AtomicsValidity
