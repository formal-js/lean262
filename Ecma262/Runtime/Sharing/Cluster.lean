module

public import Ecma262.Runtime.Sharing.Execution

@[expose] public section

namespace Ecma262.Runtime.Sharing
open Memory

variable {E A C V : Type} {x : Execution E} {ps : Participants}

/-- Link the local heaps to the cluster's identity assignments. At no
point is a particular transfer mechanism required of every embedding. -/
structure Located (g : Clusters A C) (own : Ownership C V) (ps : Participants) : Prop where
  participant : ∀ a p, ps a = some p → ∃ agent, g.signifier agent = a
  settings : ∀ agent p, ps (g.signifier agent) = some p →
    Platform.ofSettings p.dispatch.host.agent = g.platform (g.cluster agent)
  blocks : ∀ agent p block n, ps (g.signifier agent) = some p →
    p.finish.sharedBlocks block = some n → own.owner (.block block) = g.cluster agent

namespace Located
variable {g : Clusters A C} {own : Ownership C V} {a b : A} {i n k : Nat}

theorem same (loc : Located g own ps) (ha : ps (g.signifier a) = some left)
    (hb : ps (g.signifier b) = some right)
    (sender : left.finish.sharedBlocks i = some n)
    (receiver : right.finish.sharedBlocks i = some k) : g.cluster a = g.cluster b :=
  (loc.blocks _ _ _ _ ha sender).symm.trans (loc.blocks _ _ _ _ hb receiver)

theorem transfer (loc : Located g own ps) (valid : Valid x ps)
    (got : At x ps recv (.receive msg)) :
    ∃ sent a b left right, At x ps sent (.send msg) ∧ x.hostSync sent recv ∧
      g.signifier a = x.agent sent ∧ g.signifier b = x.agent recv ∧
      ps (g.signifier a) = some left ∧ ps (g.signifier b) = some right ∧
      Connected g.canShare a b ∧
      Platform.ofSettings left.dispatch.host.agent = Platform.ofSettings right.dispatch.host.agent ∧
      ∀ key : Waiters.Key, key.block = msg.data → own.owner (.waiter key) = g.cluster a ∧
        own.owner (.waiter key) = g.cluster b := by
  obtain ⟨sent,left,right,send,sync,_,_,sa,sb,holds,held⟩ := delivery valid got
  obtain ⟨a,e⟩ := loc.participant _ _ sa
  obtain ⟨b,f⟩ := loc.participant _ _ sb
  rw [←e] at sa
  rw [←f] at sb
  have group := loc.same sa sb (holds _ _ msg.data_size) (held _ _ msg.data_size)
  refine ⟨sent,a,b,left,right,send,sync,e,f,sa,sb,(g.maximal _ _).mp group,?_,?_⟩
  · rw [loc.settings _ _ sa,loc.settings _ _ sb,group]
  · intro key eq
    rw [own.listOwner,eq,loc.blocks _ _ _ _ sa (holds _ _ msg.data_size),group]
    exact ⟨rfl,rfl⟩

end Located

/-- A single uninterrupted agent run is a session with no host events.
The map of operational occurrences and the fresh-allocation condition
are preserved literally. -/
def uninterrupted (r : AgentRun) : Participant where
  dispatch := r.dispatch
  start := r.start
  finish := r.finish
  marks := r.finish.memoryEvents.map Mark.operation
  made := fun b => False ∨ r.created b
  empty := r.empty
  initialCalls := r.initialCalls
  run := .run (events := r.finish.memoryEvents) .start r.evaluates (by simp [r.empty])

def lift (rs : Nat → Option AgentRun) : Participants := fun a => (rs a).map uninterrupted

theorem logs_lift (rs : Nat → Option AgentRun) : logs (lift rs) = logsOf rs := by
  funext a
  simp only [logs,logsOf,marks,lift]
  cases rs a with
  | none => rfl
  | some r =>
    change (r.finish.memoryEvents.map Mark.operation).map Mark.entry = _
    simp [List.map_map,Function.comp_def,Mark.entry]

theorem valid_lift {rs : Nat → Option AgentRun} (v : ValidRuns x rs)
    (host : x.hostSpecific) (ids : ∀ a p, rs a = some p → p.dispatch.host.agentSignifier = a) :
    Valid x (lift rs) where
  emitted := by rw [logs_lift]; exact v.generated
  memory := v.valid
  host := host
  owners := by
    intro a p eq
    obtain ⟨run,h,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact ids _ _ h
  uniqueCreator := by
    intro a b p q i ha hb made made'
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hb
    exact v.uniqueCreator a b u w i hu hw (made.resolve_left id) (made'.resolve_left id)
  capacities := by
    intro a b p q i n k ha hb ca cb
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hb
    exact v.capacities _ _ _ _ _ _ _ hu hw ca cb
  bounds := by
    intro e r evt
    obtain ⟨u,cap,eq,ok,le⟩ := v.bounds _ _ evt
    exact ⟨uninterrupted u,cap,by simp [lift,eq],ok,le⟩
  growth := by
    obtain ⟨mo,order,observed⟩ := v.growth
    rw [logs_lift]
    refine ⟨mo,order,?_⟩
    intro a p eq
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact observed _ _ hu
  delivery := by
    intro recv msg got
    obtain ⟨p,h,m⟩ := participant got
    obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp h
    simp [uninterrupted] at m

end Ecma262.Runtime.Sharing
