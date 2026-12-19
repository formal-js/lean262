module

public import Ecma262.Runtime.AtomicsValidity.Access

@[expose] public section

namespace Ecma262.Runtime.AtomicsValidity
open Memory Buffer AtomicsAudit AtomicModification DataBlocks
open WeakConstructors (enter)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {E : Type} {x : Execution E} {wit : ExecutionWitness x} {platform : Platform}
  {runs : Nat → Option AgentRun} {r initial : Realm} {h final : Heap}
  {args : List Value} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {v : Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- All six installed read-modify-write operations. The update in the
completed execution has exactly the bytes specified by the arithmetic or
bitwise operation on the chosen old bytes and the encoded argument. -/
theorem modify (joint : CompletedRuns wit platform runs) (kind : AtomicModification.Kind)
    (installed : Installed r h)
    (call : Runs dispatch h (publicCall r (.main kind.method) args) final (.ok v))
    (cut : Cut runs dispatch final) :
    ∃ fn mid a n, ∃ (p : Prepared dispatch r args (enter h r fn) mid a n)
        (old : Bytes) (width : old.length = a.view.element.size),
      let t := a.view.element
      let i := a.index
      let payload := encoded host.agent p.compatible
      let op := kind.modifier t host.agent
      Link r h (.main kind.method) fn ∧
      v = typedValue (rawBytesToNumeric t old platform.littleEndian width) ∧
      op old payload = formula kind platform.littleEndian width (encoded_length (agent := host.agent) p.compatible) ∧
      (op old payload).length = t.size ∧
      ∃ c s, mid.objects a.view.buffer = some c ∧ c.buffer = some s ∧
        ((∃ block cap, s.data = some (.shared block cap) ∧ i+t.size ≤ cap ∧
          final = {emit mid [⟨.rmw ⟨block,i,t.size⟩ payload op,old⟩] with contexts := h.contexts} ∧
          Updated joint host.agentSignifier mid.memoryEvents.length ⟨block,i,t.size⟩ old payload op) ∨
        (∃ xs, s.data = some (.localBytes xs) ∧ i+t.size ≤ xs.length ∧
          old = (xs.drop i).take t.size ∧ final = {mid.set a.view.buffer {c with buffer := some {s with
            data := some (.localBytes (replaceBytes xs i (op old payload)))}} with contexts := h.contexts})) := by
  obtain ⟨fn,link⟩ := installed.methods (.main kind.method)
  obtain ⟨stop,mid,a,n,_,p,act,rfl,back⟩ := (installed.modify kind link).mp call
  obtain ⟨c,s,b,live,found,data,limit⟩ := accessible act
  have endian : platform.littleEndian = host.agent.littleEndian :=
    congrArg Platform.littleEndian (cut.settings joint).symm
  cases b with
  | shared block cap =>
    obtain ⟨old,width,eq,read⟩ := (shared_iff live found data limit p.compatible).mp act
    cases read
    rw [eq] at back
    exact ⟨fn,mid,a,n,p,old,width,link,by rw [endian]; rfl,
      by rw [endian]; exact formula_eq p.integer width (encoded_length (agent := host.agent) p.compatible),
      size width (encoded_length (agent := host.agent) p.compatible),c,s,live,found,
      .inl ⟨block,cap,data,limit,back,cut.updated joint (by rw [back]; rfl)⟩⟩
  | packed block =>
    obtain ⟨xs,rfl⟩ := LocalBytes.represented block
    have length : a.index + a.view.element.size ≤ xs.length := limit
    have width := slice_size length
    obtain ⟨eq,read⟩ := (local_iff live found data length p.compatible kind).mp act
    cases read
    rw [eq] at back
    exact ⟨fn,mid,a,n,p,_,width,link,by rw [endian]; rfl,
      by rw [endian]; exact formula_eq p.integer width (encoded_length (agent := host.agent) p.compatible),
      size width (encoded_length (agent := host.agent) p.compatible),c,s,live,found,
      .inr ⟨xs,data,length,rfl,back⟩⟩

/-- The comparison uses the captured block and encoded bytes. A miss
cannot supply another read. A hit supplies exactly the replacement bytes.
Both cases occupy one position even when the host inserts other events. -/
theorem compareExchange (joint : CompletedRuns wit platform runs)
    (installed : Installed r h)
    (call : Runs dispatch h (publicCall r (.main .compareExchange) args) final (.ok v))
    (cut : Cut runs dispatch final) :
    ∃ fn mid a captured e n, ∃ (p : Compared dispatch r args (enter h r fn) mid a captured e n)
        (old : Bytes) (width : old.length = a.view.element.size),
      let t := a.view.element
      let i := a.index
      let expected := encoded host.agent p.compatible.1
      let payload := encoded host.agent p.compatible.2
      Link r h (.main .compareExchange) fn ∧
      v = typedValue (rawBytesToNumeric t old platform.littleEndian width) ∧
      ((∃ block cap, captured.data = some (.shared block cap) ∧ i+t.size ≤ cap ∧
        final = {emit mid [exchange ⟨block,i,t.size⟩ expected payload old] with contexts := h.contexts} ∧
        (if byteListEqual old expected then
          Updated joint host.agentSignifier mid.memoryEvents.length ⟨block,i,t.size⟩ old payload
            (fun _ new => new)
        else Only joint host.agentSignifier mid.memoryEvents.length ⟨block,i,t.size⟩ old)) ∨
      (∃ orig c s xs, captured.data = some (.localBytes orig) ∧
        mid.objects a.view.buffer = some c ∧ c.buffer = some s ∧
        AtGeneration s captured.retired.length xs ∧ old = (xs.drop i).take t.size ∧
        final = {(if byteListEqual old expected then
          mid.set a.view.buffer {c with buffer := some (changeGeneration s captured.retired.length
            (replaceBytes xs i payload))} else mid) with contexts := h.contexts})) := by
  obtain ⟨fn,link⟩ := installed.methods (.main .compareExchange)
  obtain ⟨stop,mid,a,captured,e,n,b,p,old,width,data,act,eq,back⟩ :=
    (installed.compareExchange link).mp call
  have endian : platform.littleEndian = host.agent.littleEndian :=
    congrArg Platform.littleEndian (cut.settings joint).symm
  refine ⟨fn,mid,a,captured,e,n,p,old,width,link,by rw [endian]; exact eq,?_⟩
  cases b with
  | shared block cap =>
    unfold compareBytes at act
    have range := compare_range act
    obtain ⟨_,_,_,_,stopEq,read⟩ := (compare_iff range).mp act
    cases read
    rw [stopEq] at back
    refine .inl ⟨block,cap,data,range,back,?_⟩
    by_cases hit : old = encoded host.agent p.compatible.1
    · simp only [exchange,ite_eq_left hit] at back
      simp only [byteListEqual,decide_eq_true_eq,ite_eq_left hit]
      exact cut.updated joint (by rw [back]; rfl)
    · simp only [exchange,ite_eq_right hit] at back
      simp only [byteListEqual,decide_eq_true_eq,ite_eq_right hit]
      exact cut.only joint (by rw [back]; rfl)
  | packed block =>
    obtain ⟨orig,rfl⟩ := LocalBytes.represented block
    unfold compareBytes at act
    obtain ⟨c,s,xs,live,found,capture⟩ := captured_block act
    obtain ⟨stopEq,read⟩ := (local_compare_iff live found capture).mp act
    cases read
    rw [stopEq] at back
    refine .inr ⟨orig,c,s,xs,data,live,found,capture,rfl,?_⟩
    simpa only [byteListEqual,decide_eq_true_eq] using back

end Ecma262.Runtime.AtomicsValidity
