module

public import Ecma262.Runtime.AtomicModification.Method
public import Ecma262.Runtime.Builtins

@[expose] public section

namespace Ecma262.Runtime.AtomicModification
open Memory Buffer DataBlocks

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {E : Type} {x : Execution E} {agent : Nat} {runs : Nat → Option AgentRun}
    {δ : Dispatch} {start finish : Heap} {r : Realm} {args : List Value}
    {fn : ObjectId} {recv result : Value} {opts : ScriptSyntax.Options}
    {post : List MemoryEntry} {kind : Kind}

/-- sec-atomicreadmodifywrite and sec-getmodifysetvalueinbuffer.
The prefix includes the possibly effectful argument conversions. The
remaining heap transition is either a local replacement with no event,
or exactly one shared event, at the same index for the load and store.
The returned value always decodes the *old* bytes. Any subsequent
events in this agent are allowed in the embedding execution. -/
theorem modification (run : Runs δ start (builtinCall r fn (.atomics kind.method) recv args opts)
    finish (.ok result)) (v : ValidRuns x runs)
    (embedded : logsOf runs agent = finish.memoryEvents ++ post) :
    ∃ mid a n, ∃ (p : Prepared δ r args start mid a n)
        (old : Bytes) (width : old.length = a.view.element.size),
      let t := a.view.element
      let i := a.index
      let payload := encoded δ.host.agent p.compatible
      let op := kind.modifier t δ.host.agent
      result = typedValue (rawBytesToNumeric t old δ.host.agent.littleEndian width) ∧
      op old payload = formula kind δ.host.agent.littleEndian width (encoded_length (agent := δ.host.agent) p.compatible) ∧
      (op old payload).length = t.size ∧
      ∃ c s, mid.objects a.view.buffer = some c ∧ c.buffer = some s ∧
        ((∃ block cap, s.data = some (.shared block cap) ∧ i+t.size ≤ cap ∧
          finish = emit mid [⟨.rmw ⟨block,i,t.size⟩ payload op,old⟩] ∧
          Occurs x agent mid.memoryEvents.length
            (fun e => Update x e ⟨block,i,t.size⟩ old payload op)) ∨
        (∃ xs, s.data = some (.localBytes xs) ∧ i+t.size ≤ xs.length ∧
          old = (xs.drop i).take t.size ∧ finish.memoryEvents = mid.memoryEvents ∧
          finish = mid.set a.view.buffer {c with buffer := some {s with
            data := some (.localBytes (replaceBytes xs i (op old payload)))}})) := by
  obtain ⟨mid,a,n,raw,p,act,rfl⟩ :=
    (method_iff (δ := δ) (h := start) (r := r) (args := args) (h' := finish) (result := result) kind).mp run
  obtain ⟨c,s,b,live,found,data,limit⟩ := accessible act
  cases b with
  | shared block cap =>
    obtain ⟨old,width,eq,read⟩ := (shared_iff live found data limit p.compatible).mp act
    cases read
    rw [eq] at embedded
    exact ⟨mid,a,n,p,old,width,rfl,formula_eq p.integer width (encoded_length (agent := δ.host.agent) p.compatible),
      size width (encoded_length (agent := δ.host.agent) p.compatible),c,s,live,found,
      .inl ⟨block,cap,data,limit,eq,generated_update v.generated v.valid embedded⟩⟩
  | packed block =>
    obtain ⟨xs,rfl⟩ := LocalBytes.represented block
    have length : a.index + a.view.element.size ≤ xs.length := limit
    have width := slice_size length
    obtain ⟨eq,read⟩ := (local_iff live found data length p.compatible kind).mp act
    cases read
    exact ⟨mid,a,n,p,_,width,rfl,formula_eq p.integer width (encoded_length (agent := δ.host.agent) p.compatible),
      size width (encoded_length (agent := δ.host.agent) p.compatible),c,s,live,found,
      .inr ⟨xs,data,length,rfl,by rw [eq]; rfl,eq⟩⟩

/-- sec-atomiccompareexchangeinsharedblock. Testing equality is outside
the modifier. A successful comparison uses the second projection, while
a failed comparison is a single SC, NoTear read that cannot supply any
other read. Neither path contains a separate comparison event. -/
theorem comparison (run : Runs δ start (builtinCall r fn (.atomics .compareExchange) recv args opts)
    finish (.ok result)) (v : ValidRuns x runs)
    (embedded : logsOf runs agent = finish.memoryEvents ++ post) :
    ∃ mid a initial e n, ∃ (p : Compared δ r args start mid a initial e n)
        (old : Bytes) (width : old.length = a.view.element.size),
      let t := a.view.element
      let i := a.index
      let expected := encoded δ.host.agent p.compatible.1
      let payload := encoded δ.host.agent p.compatible.2
      result = typedValue (rawBytesToNumeric t old δ.host.agent.littleEndian width) ∧
      ((∃ block cap, initial.data = some (.shared block cap) ∧ i+t.size ≤ cap ∧
        finish = emit mid [exchange ⟨block,i,t.size⟩ expected payload old] ∧
        Occurs x agent mid.memoryEvents.length (fun u =>
          if byteListEqual old expected then
            Update x u ⟨block,i,t.size⟩ old payload (fun _ new => new)
          else Read x u ⟨block,i,t.size⟩ old ∧ ¬(x.event u).writes ∧ ∀ y, ¬x.readsFrom y u)) ∨
      (∃ orig c s xs, initial.data = some (.localBytes orig) ∧
        mid.objects a.view.buffer = some c ∧ c.buffer = some s ∧
        AtGeneration s initial.retired.length xs ∧ old = (xs.drop i).take t.size ∧
        finish.memoryEvents = mid.memoryEvents ∧
        finish = (if byteListEqual old expected then
          mid.set a.view.buffer {c with buffer := some (changeGeneration s initial.retired.length
            (replaceBytes xs i payload))} else mid))) := by
  obtain ⟨mid,a,initial,e,n,b,p,old,width,data,act,eq⟩ :=
    (compare_method_iff (δ := δ) (h := start) (r := r) (args := args)
      (h' := finish) (result := result)).mp run
  refine ⟨mid,a,initial,e,n,p,old,width,eq,?_⟩
  cases b with
  | shared block cap =>
    unfold compareBytes at act
    have range := compare_range act
    obtain ⟨_,_,_,_,final,read⟩ := (compare_iff range).mp act
    cases read
    refine .inl ⟨block,cap,data,range,final,?_⟩
    rw [final] at embedded
    by_cases hit : old = encoded δ.host.agent p.compatible.1
    · simp only [exchange,ite_eq_left hit] at embedded
      simp only [byteListEqual,decide_eq_true_eq,ite_eq_left hit]
      exact generated_update v.generated v.valid embedded
    · simp only [exchange,ite_eq_right hit] at embedded
      simp only [byteListEqual,decide_eq_true_eq,ite_eq_right hit]
      exact generated_miss v.generated v.valid embedded
  | packed block =>
    obtain ⟨orig,rfl⟩ := LocalBytes.represented block
    unfold compareBytes at act
    obtain ⟨c,s,xs,live,found,captured⟩ := captured_block act
    obtain ⟨final,read⟩ := (local_compare_iff live found captured).mp act
    cases read
    refine .inr ⟨orig,c,s,xs,data,live,found,captured,rfl,?_,?_⟩
    · rw [final]; split <;> rfl
    · simpa only [byteListEqual,decide_eq_true_eq] using final

end Ecma262.Runtime.AtomicModification
