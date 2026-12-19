module

public import Ecma262.Runtime.AtomicsValidity.Read
public import Ecma262.Runtime.AtomicsAudit.Async

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AtomicsValidity
open Memory Buffer AtomicsAudit
open AtomicWait (Mode Destination)
open WeakConstructors (enter)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {E : Type} {x : Execution E} {wit : ExecutionWitness x} {platform : Platform}
  {runs : Nat → Option AgentRun} {r initial : Realm} {h mid final : Heap}
  {args : List Value} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {δ : Dispatch} {v seen expected : Value} {mode : Mode} {dest : Destination}
  {k : Memory.Waiters.Key} {timeout : Number} {joint : CompletedRuns wit platform runs}
local notation "dispatch" => ecmaDispatch initial opts host policy

open Memory.Waiters in
private def entry (a : Nat) (s : State) : {α : Type} → Op α → Prop
  | _, .enter k => s.Held a k
  | _, _ => True

open Memory.Waiters in
private theorem on_entry {a i can s state α} {op : Op α} {result emit}
    (step : Step a i can s op state result emit) : entry a state op := by
  cases step <;> try exact True.intro
  case enter ready _ _ =>
    simp only [entry,State.Held,State.enterCriticalSection]
    split <;> simp [State.owner,State.owners,State.modify,ready]

open Memory.Waiters in
theorem entered (step : Executes δ h (.waiter (.enter k)) final (.ok ())) :
    final.waiters.Held δ.host.agentSignifier k ∧
    (final.memoryEvents = h.memoryEvents ∨ final.memoryEvents = h.memoryEvents ++ [⟨.synchronize,[]⟩]) := by
  obtain ⟨before,after,_,emit,_,op,rfl,_⟩ := effect step
  refine ⟨on_entry op,?_⟩
  cases emit <;> simp
/-- The common read used to decide both synchronous and asynchronous
waits. Destination setup is a genuine runtime computation. It is pure for
the synchronous call. For the asynchronous call the actual buffer cell
is inspected again after promise creation, without assuming a frame
property of an arbitrary dispatch. -/
def Sample (joint : CompletedRuns wit platform runs) (δ : Dispatch) (r : Realm)
    (mode : Mode) (k : Memory.Waiters.Key) (dest : Destination) (seen : Value) (mid : Heap) :=
  ∃ before ready inside o cap t captured actual,
    (t = Element.i32 ∨ t = Element.i64) ∧
    (∃ cell, before.objects o = some cell ∧ cell.buffer = some captured) ∧
    captured.data = some (.shared k.block cap) ∧
    Runs δ before (AtomicWait.newDestination r mode) ready (.ok dest) ∧
    Executes δ ready (.waiter (.enter k)) inside (.ok ()) ∧
    inside.waiters.Held δ.host.agentSignifier k ∧
    (∃ cell, inside.objects o = some cell ∧ cell.buffer = some actual) ∧
    (mode = .sync ∨ ready.objects o = before.objects o → actual = captured) ∧
    ∃ (bs : Bytes) (width : bs.length = t.size),
      seen = typedValue (rawBytesToNumeric t bs platform.littleEndian width) ∧
      ((∃ block capacity, actual.data = some (.shared block capacity) ∧ k.offset + t.size ≤ capacity ∧
        mid = DataBlocks.emit inside [⟨.read ⟨block,k.offset,t.size⟩ true true,bs⟩] ∧
        Only joint δ.host.agentSignifier inside.memoryEvents.length ⟨block,k.offset,t.size⟩ bs) ∨
       (∃ xs, actual.data = some (.localBytes xs) ∧ bs = (xs.drop k.offset).take t.size ∧ mid = inside))

theorem sampled (joint : CompletedRuns wit platform runs)
    (wtn : Witness δ r args mode h mid k dest timeout expected seen) (cut : Cut runs δ mid) :
    Sample joint δ r mode k dest seen mid := by
  obtain ⟨_,w,pos,buf,before,block,cap,ready,inside,_,conv,_,slot,data,list,
    destination,entering,raw,rfl⟩ := wtn
  obtain ⟨_,_,_,_,_,valid,_⟩ := conv
  have typed := (waitable.mp valid).2
  obtain ⟨eq,cell,live,found⟩ := slots.mp slot
  rw [← eq] at live
  unfold Waiters.getWaiterList at list
  split at list
  case isFalse => contradiction
  cases list
  obtain ⟨c,actual,bs,live',slot',⟨width,rfl⟩,result⟩ :=
    observed (by rcases typed with l|l <;> rw [l] <;> rfl) raw
  refine ⟨before,ready,inside,w.view.buffer,cap,w.view.element,buf,actual,typed,
    ⟨cell,live,found⟩,data,destination,entering,(entered entering).1,⟨c,live',slot'⟩,?_,
    bs,width,?_,?_⟩
  · intro same
    have eq : ready.objects w.view.buffer = before.objects w.view.buffer := by
      rcases same with rfl|eq
      · cases destination; rfl
      · exact eq
    rw [stable entering,eq,live] at live'
    cases live'
    exact Option.some.inj (slot'.symm.trans found)
  · rw [← cut.settings joint]; rfl
  · rcases result with ⟨_,_,shared,fit,rfl⟩|⟨_,localData,bytes,rfl⟩
    · exact .inl ⟨_,_,shared,fit,rfl,cut.only joint rfl⟩
    · exact .inr ⟨_,localData,bytes,rfl⟩

/-- In synchronous mode the key, including block identity, necessarily
matches the completed read, independently of earlier user conversions. -/
theorem Sample.sync (sample : Sample joint δ r .sync k dest seen mid) :
    ∃ inside t, (t = Element.i32 ∨ t = Element.i64) ∧
      inside.waiters.Held δ.host.agentSignifier k ∧
      ∃ (bs : Bytes) (width : bs.length = t.size),
        seen = typedValue (rawBytesToNumeric t bs platform.littleEndian width) ∧
        mid = DataBlocks.emit inside [⟨.read ⟨k.block,k.offset,t.size⟩ true true,bs⟩] ∧
        Only joint δ.host.agentSignifier inside.memoryEvents.length ⟨k.block,k.offset,t.size⟩ bs := by
  obtain ⟨_,_,inside,_,_,t,_,_,kind,_,shared,_,_,held,_,same,bs,width,ret,data⟩ := sample
  cases same (.inl rfl)
  rcases data with ⟨_,_,slot,_,eq,only⟩|⟨_,slot,_⟩
  · cases shared.symm.trans slot
    exact ⟨inside,t,kind,held,bs,width,ret,eq,only⟩
  · cases shared.symm.trans slot

/-- The return computation can emit synchronization events of its own.
The read's cut is before all those events, at the actual comparison. -/
theorem wait (joint : CompletedRuns wit platform runs) (mode : Mode)
    (installed : Installed r h)
    (call : Runs dispatch h (publicCall r (method mode) args) final (.ok v))
    (cut : Cut runs dispatch final) :
    ∃ fn stop mid k dest t expected seen,
      Link r h (method mode) fn ∧
      Witness dispatch r args mode (enter h r fn) mid k dest t expected seen ∧
      Sample joint dispatch r mode k dest seen mid ∧
      Runs dispatch mid (AtomicWait.waitInSection r k dest (AtomicWait.realTimeout t) expected seen)
        stop (.ok v) ∧ final = {stop with contexts := h.contexts} := by
  obtain ⟨fn,link⟩ := installed.methods (method mode)
  obtain ⟨stop,raw,back⟩ := (installed.success link).mp call
  obtain ⟨_,_,_,_,_,_,wtn,rest⟩ := (witness_iff (mode := mode)).mp raw
  have stopCut : Cut runs dispatch stop := cut.same (by rw [back])
  exact ⟨fn,stop,_,_,_,_,_,_,link,wtn,sampled joint wtn (stopCut.before rest),rest,back⟩

end Ecma262.Runtime.AtomicsValidity
