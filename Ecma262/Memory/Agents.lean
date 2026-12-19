module

public import Ecma262.Runtime.MemoryTrace

@[expose] public section

namespace Ecma262.Memory

/-- Event occurrences carry identity separately from their fields. The same
occurrence type indexes the records, graph relations and waiter trace. -/
structure AgentEventsRecord (E : Type) where
  agentSignifier : Nat
  eventList : List E := []
  agentSynchronizesWith : List (E × E) := []

structure ChosenValueRecord (E : Type) where
  event : E
  chosenValue : Bytes

structure CandidateExecution (E : Type) where
  eventsRecords : List (AgentEventsRecord E) := []
  chosenValues : List (ChosenValueRecord E) := []

variable {E : Type}

namespace CandidateExecution

def empty : CandidateExecution E := {}

def initial (members : List Nat) : CandidateExecution E :=
  {eventsRecords := members.map fun a => {agentSignifier := a}}

def eventSet (c : CandidateExecution E) (e : E) : Prop :=
  ∃ recd ∈ c.eventsRecords, e ∈ recd.eventList

def sharedDataBlockEventSet (c : CandidateExecution E) (event : E → Event) (e : E) :=
  c.eventSet e ∧ (event e).region.isSome = true

def hostEventSet (c : CandidateExecution E) (event : E → Event) (e : E) :=
  c.eventSet e ∧ ¬ c.sharedDataBlockEventSet event e

def agentOrder (c : CandidateExecution E) (e f : E) : Prop :=
  ∃ recd ∈ c.eventsRecords, ∃ i j : Nat, recd.eventList[i]? = some e ∧
    recd.eventList[j]? = some f ∧ i < j

def agentSync (c : CandidateExecution E) (e f : E) : Prop :=
  ∃ recd ∈ c.eventsRecords, (e,f) ∈ recd.agentSynchronizesWith

def hasChoice (c : CandidateExecution E) (e : E) (bytes : Bytes) : Prop :=
  ⟨e,bytes⟩ ∈ c.chosenValues

theorem initial_no_events (members : List Nat) (e : E) :
    ¬ (initial members).eventSet e := by simp [initial, eventSet]

/-- A release carries no predecessor. The subsequent acquisition records
the pair in the acquiring agent's record. -/
def extend (a : Nat) (e : E) (prev : Option E) (r : AgentEventsRecord E) :=
  if r.agentSignifier = a then
    {r with eventList := r.eventList ++ [e],
            agentSynchronizesWith := r.agentSynchronizesWith ++ prev.toList.map (·, e)}
  else r

def append (c : CandidateExecution E) (a : Nat) (e : E) (prev : Option E)
    (choice : Option Bytes) : CandidateExecution E :=
  ⟨c.eventsRecords.map (extend a e prev),
   c.chosenValues ++ choice.toList.map (ChosenValueRecord.mk e)⟩

def positioned (c : CandidateExecution E) (x : Execution E) : Prop :=
  ∀ r ∈ c.eventsRecords, ∀ i e, r.eventList[i]? = some e →
    x.agent e = r.agentSignifier ∧ x.index e = i

/-- A graph supplies the occurrence names, per-agent positions and bytes
chosen during evaluation. No memory order is used to append events. -/
structure Ready (c : CandidateExecution E) (x : Execution E) (e : E)
    (prev : Option E) (choice : Option Bytes) : Prop where
  member : ∃ r ∈ c.eventsRecords, r.agentSignifier = x.agent e
  next : ∀ r ∈ c.eventsRecords, r.agentSignifier = x.agent e → x.index e = r.eventList.length
  fresh : ¬ c.eventSet e
  predecessor : ∀ p, prev = some p →
    c.eventSet p ∧ x.event p = .synchronize ∧ x.event e = .synchronize
  read : ∀ bytes, choice = some bytes ↔ (x.event e).reads ∧ bytes = x.chosen e
  size : ∀ r, (x.event e).region = some r → (x.event e).reads → (x.chosen e).length = r.size

theorem append_events {c : CandidateExecution E} {x : Execution E} {e prev choice}
    (h : c.Ready x e prev choice) (f : E) :
    (c.append (x.agent e) e prev choice).eventSet f ↔ c.eventSet f ∨ f = e := by
  constructor
  · rintro ⟨r,hr,hf⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    unfold extend at hf
    split at hf
    · simp at hf
      exact hf.imp_left fun hm => ⟨s,hs,hm⟩
    · exact .inl ⟨s,hs,hf⟩
  · rintro (⟨r,hr,hf⟩|rfl)
    · refine ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,?_⟩
      unfold extend
      split <;> simp [hf]
    · obtain ⟨r,hr,ha⟩ := h.member
      exact ⟨_, List.mem_map.mpr ⟨r,hr,rfl⟩, by simp [extend,ha]⟩

theorem append_positioned {c : CandidateExecution E} {x : Execution E} {e prev choice}
    (h : c.Ready x e prev choice) (pos : c.positioned x) :
    (c.append (x.agent e) e prev choice).positioned x := by
  intro r hr i f hi
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  unfold extend at hi ⊢
  by_cases ha : s.agentSignifier = x.agent e <;> simp only [ha, ↓reduceIte] at hi ⊢
  · by_cases small : i < s.eventList.length
    · rw [List.getElem?_append_left small] at hi
      simpa only [ha] using pos s hs i f hi
    · rw [List.getElem?_append_right (by omega)] at hi
      cases hn : i - s.eventList.length with
      | zero =>
        rw [hn] at hi
        simp at hi
        subst f
        exact ⟨rfl, (h.next s hs ha).trans (by omega)⟩
      | succ n => simp [hn] at hi
  · exact pos s hs i f hi

theorem append_choices {c : CandidateExecution E} {x : Execution E} {e prev choice}
    (h : c.Ready x e prev choice) (f : E) (bs : Bytes) :
    (c.append (x.agent e) e prev choice).hasChoice f bs ↔
      c.hasChoice f bs ∨ f = e ∧ (x.event e).reads ∧ bs = x.chosen e := by
  simp [hasChoice,append,h.read,eq_comm (a := e) (b := f), and_comm, and_assoc]

theorem order_iff {c : CandidateExecution E} {x : Execution E} (pos : c.positioned x)
    (e f : E) : c.agentOrder e f ↔ c.eventSet f ∧ x.agentOrder e f := by
  constructor
  · rintro ⟨r,hr,i,j,hi,hj,lt⟩
    obtain ⟨he,ie⟩ := pos r hr i e hi
    obtain ⟨hf,jf⟩ := pos r hr j f hj
    exact ⟨⟨r,hr,List.mem_of_getElem? hj⟩,he.trans hf.symm, by omega⟩
  · rintro ⟨⟨r,hr,hf⟩,ha,lt⟩
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hf
    obtain ⟨af,jf⟩ := pos r hr j f hj
    have jl := (List.getElem?_eq_some_iff.mp hj).choose
    have il : x.index e < r.eventList.length := by omega
    have hi := List.getElem?_eq_getElem il
    obtain ⟨ag,ig⟩ := pos r hr _ _ hi
    have eq := x.unique _ e (ag.trans (ha.trans af).symm) ig
    rw [eq] at hi
    exact ⟨r,hr,_,j,hi,hj,by omega⟩
end CandidateExecution

/-- Finite prefixes of a possibly infinite execution. Non-event steps can
stutter. The index here orders additions to the records, not reads-from,
happens-before or the memory order. -/
inductive RecordStep (x : Execution E) : Rel (CandidateExecution E)
  | idle : RecordStep x c c
  | emit (ready : c.Ready x e prev choice) :
      RecordStep x c (c.append (x.agent e) e prev choice)

structure History (x : Execution E) where
  members : List Nat
  distinct : members.Nodup
  atTime : Nat → CandidateExecution E
  start : atTime 0 = .initial members
  step : ∀ n, RecordStep x (atTime n) (atTime (n+1))
  covers : ∀ e, ∃ n, (atTime n).eventSet e
  pairs : ∀ e f, x.agentSync e f ↔ ∃ n, (atTime n).agentSync e f

namespace History
variable {x : Execution E} (h : History x)
include h

theorem signifiers (n : Nat) :
    (h.atTime n).eventsRecords.map AgentEventsRecord.agentSignifier = h.members := by
  induction n with
  | zero => simp [h.start, CandidateExecution.initial,Function.comp_def]
  | succ n ih =>
    generalize ht : h.atTime (n+1) = c
    have step := h.step n
    rw [ht] at step
    cases step with
    | idle => exact ih
    | emit ready =>
      rw [← ih]
      simp only [CandidateExecution.append,List.map_map]
      apply List.map_congr_left
      intro r _
      simp only [Function.comp_def,CandidateExecution.extend]
      split <;> rfl

theorem positions (n : Nat) : (h.atTime n).positioned x := by
  induction n with
  | zero => simp [h.start, CandidateExecution.initial,CandidateExecution.positioned]
  | succ n ih =>
    generalize ht : h.atTime (n+1) = c
    have step := h.step n
    rw [ht] at step
    cases step with
    | idle => exact ih
    | emit ready => exact CandidateExecution.append_positioned ready ih

theorem member (e : E) : x.agent e ∈ h.members := by
  obtain ⟨n,r,hr,he⟩ := h.covers e
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp he
  rw [← h.signifiers n]
  exact List.mem_map.mpr ⟨r,hr,((h.positions n) r hr i e hi).1.symm⟩

theorem choices (n : Nat) (e : E) (bs : Bytes) :
    (h.atTime n).hasChoice e bs ↔
    (h.atTime n).eventSet e ∧ (x.event e).reads ∧ bs = x.chosen e := by
  induction n with
  | zero => simp [h.start,CandidateExecution.hasChoice,
      CandidateExecution.initial,CandidateExecution.eventSet]
  | succ n ih =>
    generalize ht : h.atTime (n+1) = c
    have step := h.step n
    rw [ht] at step
    cases step with
    | idle => exact ih
    | emit ready =>
      rw [CandidateExecution.append_choices ready,CandidateExecution.append_events ready,ih]
      grind

theorem unique_choices (n : Nat) :
    ((h.atTime n).chosenValues.map ChosenValueRecord.event).Nodup := by
  induction n with
  | zero => simp [h.start,CandidateExecution.initial]
  | succ n ih =>
    generalize ht : h.atTime (n+1) = c
    have step := h.step n
    rw [ht] at step
    cases step with
    | idle => exact ih
    | @emit _ e prev choice ready =>
      have fresh : e ∉ (h.atTime n).chosenValues.map ChosenValueRecord.event := by
        intro he
        obtain ⟨⟨f,bs⟩,hf,eq⟩ := List.mem_map.mp he
        change f = e at eq
        subst f
        exact ready.fresh ((h.choices n e bs).mp hf).1
      cases choice <;> simp [CandidateExecution.append, ih, List.nodup_append]
      simpa using fresh

theorem agentOrder_iff (e f : E) :
    x.agentOrder e f ↔ ∃ n, (h.atTime n).agentOrder e f := by
  simp only [CandidateExecution.order_iff (h.positions _), exists_and_right]
  exact (and_iff_right (h.covers f)).symm

theorem shared_iff (e : E) :
    x.shared e ↔ ∃ n, (h.atTime n).sharedDataBlockEventSet x.event e := by
  simp only [CandidateExecution.sharedDataBlockEventSet,exists_and_right]
  exact (and_iff_right (h.covers e)).symm

theorem host_iff (e : E) :
    x.hostSet e ↔ ∃ n, (h.atTime n).hostEventSet x.event e := by
  constructor
  · intro hn
    obtain ⟨n,he⟩ := h.covers e
    exact ⟨n,he,fun hs => hn hs.2⟩
  · rintro ⟨n,he,hn⟩ hs
    exact hn ⟨he,hs⟩

theorem synchronizes_iff (e f : E) :
    x.synchronizes e f ↔
      (x.readsFrom f e ∧ (x.event f).sc ∧ (x.event e).sc ∧ x.equalRange f e) ∨
      (∃ n, (h.atTime n).agentSync e f) ∨ x.hostSync e f := by
  rw [Execution.synchronizes, h.pairs]

/-- Minimality also rules out imposing transitivity on synchronizes-with. -/
theorem synchronizes_least (r : Rel E)
    (atomic : ∀ e f, x.readsFrom f e → (x.event f).sc → (x.event e).sc →
      x.equalRange f e → r e f)
    (paired : ∀ n e f, (h.atTime n).agentSync e f → r e f)
    (host : ∀ e f, x.hostSync e f → r e f)
    (e f : E) (sw : x.synchronizes e f) : r e f := by
  rcases (h.synchronizes_iff e f).mp sw with ⟨rf,s,t,eq⟩|⟨n,p⟩|hs
  · exact atomic e f rf s t eq
  · exact paired n e f p
  · exact host e f hs
end History

/-- HostEventSet contains Synchronize events too, but the host-provided
strict partial order has host-specific endpoints. -/
def Execution.hostSpecific (x : Execution E) :=
  ∀ e f, x.hostSync e f → x.event e = .host ∧ x.event f = .host

/-- A joint witness. Each waiter state accounts for precisely the
synchronization occurrences and pairs in the corresponding prefix.
Both schedules permit stuttering. -/
structure ExecutionWitness (x : Execution E) where
  history : History x
  valid : x.Valid
  host : x.hostSpecific
  aligned : ∀ e r, (x.event e).region = some r → (x.event e).reads →
    (x.event e).noTear → r.start % r.size = 0
  schedule : Waiters.Schedule
  syncs : ∀ n ref, ref ∈ (schedule.state n).cluster.syncs ↔
    ∃ e, (history.atTime n).eventSet e ∧ x.event e = .synchronize ∧ Waiters.eventRef x e = ref
  edges : ∀ n p, p ∈ (schedule.state n).cluster.edges ↔
    ∃ e f, (history.atTime n).agentSync e f ∧ (Waiters.eventRef x e, Waiters.eventRef x f) = p

theorem Execution.ref_unique {x : Execution E} {e f : E}
    (h : Waiters.eventRef x e = Waiters.eventRef x f) : e = f :=
  x.unique e f (congrArg Waiters.Sync.agent h) (congrArg Waiters.Sync.index h)

theorem ExecutionWitness.matchesExecution {x : Execution E} (w : ExecutionWitness x) :
    w.schedule.matchesExecution x := by
  constructor
  · intro n ref hr
    obtain ⟨e,_,sync,eq⟩ := (w.syncs n ref).mp hr
    exact ⟨e,eq,sync⟩
  · intro e sync
    obtain ⟨n,he⟩ := w.history.covers e
    exact ⟨n,(w.syncs n _).mpr ⟨e,he,sync,rfl⟩⟩
  · intro e f
    rw [w.history.pairs]
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨n,(w.edges n _).mpr ⟨e,f,hn,rfl⟩⟩
    · rintro ⟨n,hn⟩
      obtain ⟨a,b,pair,eq⟩ := (w.edges n _).mp hn
      obtain rfl := Execution.ref_unique (congrArg Prod.fst eq)
      obtain rfl := Execution.ref_unique (congrArg Prod.snd eq)
      exact ⟨n,pair⟩

theorem ExecutionWitness.choice_composed {x : Execution E} (w : ExecutionWitness x)
    {e : E} {n bs} (h : (w.history.atTime n).hasChoice e bs) : x.valueOfRead e bs := by
  obtain ⟨_,hr,rfl⟩ := (w.history.choices n e bs).mp h
  exact w.valid.chosenOk e hr

theorem Execution.hb_least (x : Execution E) (r : Rel E)
    (agent : ∀ a b, x.agentOrder a b → r a b)
    (sw : ∀ a b, x.synchronizes a b → r a b)
    (init : ∀ a b, (x.event a).init → x.overlapping a b → r a b)
    (trans : ∀ a b c, r a b → r b c → r a c) {a b} (before : x.hb a b) : r a b := by
  induction before with
  | edge step =>
    rcases step with ao|sync|⟨i,o⟩
    · exact agent _ _ ao
    · exact sw _ _ sync
    · exact init _ _ i o
  | trans _ _ p q => exact trans _ _ _ p q

/-- The finite-predecessor clause supplies a bound on per-agent
positions, uniformly across agents. This does not assert a bound on
time or wrongly impose the memory order on the evaluation schedule. -/
theorem Execution.eventually_after_write (x : Execution E) {mo : Rel E}
    (order : x.memoryOrder mo) {w : E} (write : (x.event w).writes) (sc : (x.event w).sc) :
    ∃ cutoff : Nat, ∀ a, cutoff ≤ x.index a → (x.event a).reads → x.equalRange a w → mo w a := by
  obtain ⟨prior,finite⟩ := order.2.2.2 w write sc
  have bounded : ∀ es : List E, ∃ n, ∀ e ∈ es, x.index e < n := by
    intro es
    induction es with
    | nil => exact ⟨0,by simp⟩
    | cons e es ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨max (x.index e + 1) n,?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl|hm
      · omega
      · have := hn f hm
        omega
  obtain ⟨n,hn⟩ := bounded (w :: prior)
  refine ⟨n,?_⟩
  intro a late read eq
  have ne : w ≠ a := by
    rintro rfl
    exact Nat.not_lt_of_le late (hn _ (.head _))
  exact (order.1.2 w a ne).resolve_right fun earlier =>
    Nat.not_lt_of_le late (hn a (.tail _ (finite a read eq earlier)))

/-- In particular, late SC reads cannot source their bytes from an older
SC write to the same range. -/
theorem Execution.eventual_sc_visibility (x : Execution E) {mo : Rel E}
    (order : x.memoryOrder mo) {w : E} (write : (x.event w).writes) (sc : (x.event w).sc) :
    ∃ cutoff : Nat, ∀ a v, cutoff ≤ x.index a → (x.event a).sc → x.equalRange a w →
      x.readsFrom a v → (x.event v).sc → x.equalRange a v → ¬mo v w := by
  obtain ⟨n,late⟩ := x.eventually_after_write order write sc
  refine ⟨n,?_⟩
  intro a v hn asc eq reads vsc av vw
  have sw : x.synchronizes v a := .inl ⟨reads,asc,vsc,av⟩
  obtain ⟨r,ha,hw⟩ := eq
  exact x.sc_no_intervening mo order a v w reads sw write sc ⟨r,hw,ha⟩
    ⟨vw,late a hn reads.1 ⟨r,ha,hw⟩⟩

/-- The four immutable choices common to all members of a cluster.
NaN payload choices are deliberately not identified by this record. -/
structure Platform where
  littleEndian : Bool
  lockFree1 : Bool
  lockFree2 : Bool
  lockFree8 : Bool
  deriving DecidableEq

def Platform.ofSettings (s : Runtime.AgentSettings) : Platform :=
  ⟨s.littleEndian,s.lockFree1,s.lockFree2,s.lockFree8⟩

/-- Communication via a chain of agents. The relation is on all agents,
including those that are no longer alive. -/
def Connected {A : Type} (canShare : Rel A) (a b : A) : Prop :=
  a = b ∨ Path (fun u v => canShare u v ∨ canShare v u) a b

structure Clusters (A C : Type) where
  signifier : A → Nat
  unique : ∀ a b, signifier a = signifier b → a = b
  thread : A → Nat
  canShare : Rel A
  cluster : A → C
  maximal : ∀ a b, cluster a = cluster b ↔ Connected canShare a b
  inhabited : ∀ c, ∃ a, cluster a = c
  platform : C → Platform

variable {A C V : Type}

theorem Clusters.share {a b : A} (g : Clusters A C) (h : g.canShare a b) :
    g.cluster a = g.cluster b := (g.maximal a b).mpr (.inr (.edge (.inl h)))

/-- Occurrence identities of specification values, as opposed to their
possibly equal contents. The identity of a waiter list is its location.
V indexes other values reachable from the three kinds of roots. -/
inductive ClusterValue (C V : Type) where
  | candidate (c : C)
  | block (b : Nat)
  | waiter (key : Waiters.Key)
  | other (v : V)

structure Ownership (C V : Type) where
  owner : ClusterValue C V → C
  reference : Rel (ClusterValue C V)
  candidate : ∀ c, owner (.candidate c) = c
  listOwner : ∀ k, owner (.waiter k) = owner (.block k.block)
  localRef : ∀ a b, reference a b → owner a = owner b

theorem Ownership.reachable (o : Ownership C V) {a b} (path : Path o.reference a b) :
    o.owner a = o.owner b := by
  induction path with
  | edge e => exact o.localRef _ _ e
  | trans _ _ h k => exact h.trans k

theorem Ownership.no_shared_descendant (o : Ownership C V) {c d : C} {v}
    (p : Path o.reference (.candidate c) v) (q : Path o.reference (.candidate d) v) : c = d := by
  simpa only [o.candidate] using (o.reachable p).trans (o.reachable q).symm

inductive Phase where
  | notStarted | active | deactivated | terminated

def Phase.live : Phase → Prop
  | .active | .deactivated => True
  | _ => False

/-- Context identities are local to the agent. The runtime stack has the
running context first and can be empty between jobs. -/
structure LocalState where
  heap : Runtime.Heap
  contexts : Nat → Option Runtime.ExecutionContext
  stack : List Nat
  stackMatches : stack.map contexts = heap.contexts.map some
  keptValues : ∀ v ∈ heap.keptAlive, v.kind = .object ∨ v.kind = .symbol
  canBlock : Bool

def LocalState.running (s : LocalState) := s.heap.contexts.head?

def LocalState.initial (s : LocalState) :=
  s.heap.registry = [] ∧ s.heap.moduleOrder = 0 ∧ s.heap.keptAlive = []

/-- A reset is permitted between evaluations only when no assigned
order is still pending. Ordinary increments use the runtime command. -/
def LocalState.noPending (s : LocalState) :=
  ∀ id m, s.heap.modules id = some m → ∀ i, m.asyncEvaluationOrder ≠ .order i

def LocalState.counterStep (s t : LocalState) :=
  t.heap.moduleOrder = s.heap.moduleOrder ∨
  t.heap.moduleOrder = s.heap.moduleOrder + 1 ∨
  (s.noPending ∧ t.heap.moduleOrder = 0)

/-- The signifier qualifies the local identities of the agent's record,
stack, and execution contexts. Only the thread and cluster references
can be shared. -/
structure Agent (E : Type) where
  signifier : Nat
  thread : Nat
  platform : Platform
  state : LocalState
  candidateExecution : CandidateExecution E

def Agent.contextIdentity (a : Agent E) (context : Nat) := (a.signifier,context)

def operationalEntry (m : Runtime.MemoryEntry) : Bool :=
  match m.event with | .host => false | _ => true

def Execution.entry (x : Execution E) (e : E) : Runtime.MemoryEntry :=
  match x.event e with
  | .read .. | .rmw .. => ⟨x.event e,x.chosen e⟩
  | _ => ⟨x.event e,[]⟩

theorem Execution.entry_matches (x : Execution E) (e : E) :
    (x.entry e).matchesEvent x e := by
  cases h : x.event e <;> simp [Execution.entry,h,Runtime.MemoryEntry.matchesEvent,Event.reads]

/-- Each time has a cluster-wide record of evaluation. Access through
each agent projects that same record, including the initial prefix. -/
structure World (A C V : Type) where
  groups : Clusters A C
  values : Ownership C V
  occurrences : C → Type
  graph : ∀ c, Execution (occurrences c)
  history : ∀ c, History (graph c)
  members : ∀ c i, i ∈ (history c).members ↔ ∃ a, groups.cluster a = c ∧ groups.signifier a = i
  state : Nat → A → LocalState
  startup : ∀ a, (state 0 a).initial
  counter : ∀ n a, (state n a).counterStep (state (n+1) a)
  log : ∀ n c r, r ∈ ((history c).atTime n).eventsRecords →
    ∀ a, groups.cluster a = c → groups.signifier a = r.agentSignifier →
      (state n a).heap.memoryEvents = (r.eventList.map (graph c).entry).filter operationalEntry
  registry : ∀ n a, ∃ extra, (state (n+1) a).heap.registry = (state n a).heap.registry ++ extra
  shareThread : ∀ n a b, a ≠ b → groups.thread a = groups.thread b → (state n a).canBlock = false
  blocks : ∀ n a b cap, (state n a).heap.sharedBlocks b = some cap →
    values.owner (.block b) = groups.cluster a
  eventBlock : ∀ c e r, ((graph c).event e).region = some r →
    values.reference (.candidate c) (.block r.block)

def World.agent (w : World A C V) (n : Nat) (a : A) :
    Agent (w.occurrences (w.groups.cluster a)) :=
  ⟨w.groups.signifier a,w.groups.thread a,w.groups.platform (w.groups.cluster a),w.state n a,
    (w.history (w.groups.cluster a)).atTime n⟩

theorem World.context_exclusive (w : World A C V) {a b : A} {i j n m}
    (eq : (w.agent n a).contextIdentity i = (w.agent m b).contextIdentity j) :
    a = b ∧ i = j :=
  ⟨w.groups.unique _ _ (congrArg Prod.fst eq),congrArg Prod.snd eq⟩

theorem World.initial (w : World A C V) (a : A) :
    (w.agent 0 a).candidateExecution = .initial (w.history (w.groups.cluster a)).members :=
  (w.history _).start

theorem World.event_owned (w : World A C V) {c e r}
    (region : ((w.graph c).event e).region = some r) : w.values.owner (.block r.block) = c :=
  (w.values.localRef _ _ (w.eventBlock c e r region)).symm.trans (w.values.candidate c)

theorem World.registry_grows (w : World A C V) (a : A) {n m} (le : n ≤ m) :
    ∃ extra, (w.state m a).heap.registry = (w.state n a).heap.registry ++ extra := by
  induction le with
  | refl => exact ⟨[],by simp⟩
  | @step m _ ih =>
    obtain ⟨xs,hx⟩ := ih
    obtain ⟨ys,hy⟩ := w.registry m a
    exact ⟨xs ++ ys,by rw [hy,hx,List.append_assoc]⟩

/-- Host observations are predicates on the entire trace. A blocking
wait is a synchronous wait for an external event with no time bound;
it need not actually last forever. An evaluation means a step of an
ECMAScript algorithm (there may be many such steps between events). -/
structure Scheduling (w : World A C V) where
  phase : Nat → A → Phase
  evaluates : Nat → A → Prop
  blocked : Nat → A → Prop
  causesBlock : Nat → A → A → Prop
  blockingAPI : Nat → A → A → Prop
  programmaticTermination : Nat → A → A → Prop
  reliableDetection : Nat → A → Nat → Prop
  noRestart : ∀ n a, phase n a = .terminated → phase (n+1) a = .terminated
  noUnstart : ∀ n a, phase (n+1) a = .notStarted → phase n a = .notStarted
  allowed : ∀ n a, evaluates n a → phase n a = .active ∧ ¬ blocked n a
  recorded : ∀ n c e, ¬ ((w.history c).atTime n).eventSet e →
    ((w.history c).atTime (n+1)).eventSet e → (w.graph c).event e ≠ .host →
    ∀ a, w.groups.signifier a = (w.graph c).agent e → evaluates n a
  serialized : ∀ n a b, evaluates n a → evaluates n b →
    w.groups.thread a = w.groups.thread b → a = b
  waits : ∀ n a, blocked n a → (phase n a).live ∧ (w.state n a).running.isSome = true
  causes : ∀ n a b, causesBlock n a b → ¬ blocked n b ∧ blocked (n+1) b

variable {w : World A C V}

def Scheduling.available (s : Scheduling w) (n : Nat) (a : A) :=
  s.phase n a = .active ∧ ¬s.blocked n a

theorem Scheduling.event_performed (s : Scheduling w) {c} (e : w.occurrences c)
    (operational : (w.graph c).event e ≠ .host) :
    ∃ n a, w.groups.cluster a = c ∧ w.groups.signifier a = (w.graph c).agent e ∧
      s.evaluates n a ∧ s.available n a ∧
      ((w.graph c).entry e) ∈ (w.state (n+1) a).heap.memoryEvents := by
  obtain ⟨m,hm⟩ := (w.history c).covers e
  induction m with
  | zero =>
    rw [(w.history c).start] at hm
    exact False.elim (CandidateExecution.initial_no_events _ _ hm)
  | succ n ih =>
    by_cases earlier : ((w.history c).atTime n).eventSet e
    · exact ih earlier
    obtain ⟨a,hc,ha⟩ := (w.members c _).mp ((w.history c).member e)
    have step := s.recorded n c e earlier hm operational a ha
    refine ⟨n,a,hc,ha,step,s.allowed n a step,?_⟩
    obtain ⟨r,hr,he⟩ := hm
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp he
    have pos := (w.history c).positions (n+1) r hr i e hi
    rw [w.log (n+1) c r hr a hc (ha.trans pos.1)]
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨e,he,rfl⟩,?_⟩
    unfold operationalEntry
    rw [← ((w.graph c).entry_matches e).1]
    cases eq : (w.graph c).event e <;> try rfl
    exact False.elim (operational eq)

def Scheduling.externalTermination (s : Scheduling w) (n : Nat) (a : A) :=
  (s.phase n a).live ∧ s.phase (n+1) a = .terminated ∧
    ¬∃ actor, w.groups.cluster actor = w.groups.cluster a ∧ s.programmaticTermination n actor a

/-- If an agent is deactivated for good, its cluster cannot continue
to run. Reliable detection means the host provides an API capable of
reporting the victim's signifier, not that a survivor must call it. -/
structure Embedding (s : Scheduling w) : Prop where
  deactivate : ∀ n a, (∀ m, n ≤ m → s.phase m a = .deactivated) →
    ∃ k, n ≤ k ∧ ∀ m, k ≤ m → ∀ b, w.groups.cluster b = w.groups.cluster a →
      s.phase m b ≠ .active
  terminate : ∀ n a, s.externalTermination n a →
    (∀ b, w.groups.cluster b = w.groups.cluster a → s.phase (n+1) b = .terminated) ∨
    (∃ b, w.groups.cluster b = w.groups.cluster a ∧ (s.phase (n+1) b).live ∧
      s.reliableDetection n b (w.groups.signifier a))

/-- Progress applies while the embedding keeps the agent or thread
available. In particular, shared-thread fairness is collective, not a
per-agent promise of fairness. The quantification over all starting
positions rules out a last step followed by indefinite starvation. -/
structure ForwardProgress (s : Scheduling w) : Prop where
  canBlock : ∀ n a, s.blocked n a → (w.state n a).canBlock = true
  dedicated : ∀ n a, (∀ b, w.groups.thread a = w.groups.thread b → a = b) →
    (∀ m, n ≤ m → s.available m a) → ∃ k, n ≤ k ∧ s.evaluates k a
  shared : ∀ n a b, a ≠ b → w.groups.thread a = w.groups.thread b →
    (∀ m, n ≤ m → ∃ c, w.groups.thread c = w.groups.thread a ∧ s.available m c) →
    ∃ k, n ≤ k ∧ ∃ c, w.groups.thread c = w.groups.thread a ∧ s.evaluates k c
  explicit : ∀ n a b, a ≠ b → s.causesBlock n a b → s.blockingAPI n a b

theorem ForwardProgress.dedicated_of_blocked {s : Scheduling w} (h : ForwardProgress s)
    {n a} (wait : s.blocked n a) (b : A) (thread : w.groups.thread a = w.groups.thread b) :
    a = b := by
  apply Classical.byContradiction
  intro ne
  have allowed := h.canBlock n a wait
  rw [w.shareThread n a b ne thread] at allowed
  contradiction

theorem ForwardProgress.shared_active {s : Scheduling w} (h : ForwardProgress s)
    {n a b} (ne : a ≠ b) (thread : w.groups.thread a = w.groups.thread b)
    (active : ∀ m, n ≤ m → s.phase m a = .active) :
    ∃ k, n ≤ k ∧ ∃ c, w.groups.thread c = w.groups.thread a ∧ s.evaluates k c :=
  h.shared n a b ne thread fun m le =>
    ⟨a,rfl,active m le,fun wait => ne (h.dedicated_of_blocked wait b thread)⟩

theorem Embedding.detect_survivor {s : Scheduling w} (h : Embedding s) {n a b}
    (ext : s.externalTermination n a) (same : w.groups.cluster b = w.groups.cluster a)
    (live : (s.phase (n+1) b).live) :
    ∃ c, w.groups.cluster c = w.groups.cluster a ∧ (s.phase (n+1) c).live ∧
      s.reliableDetection n c (w.groups.signifier a) := by
  rcases h.terminate n a ext with all|detect
  · rw [all b same] at live
    exact False.elim live
  · exact detect

/-- Programs formed from completed agent runs. The host may intersperse
its own events in each log. Erasing only those entries must recover the
actual operational log exactly, including the choices and their order.
The auxiliary indices of the waiter schedule are in the full EventList. -/
structure CompletedRuns {x : Execution E} (wit : ExecutionWitness x)
    (platform : Platform) (runs : Nat → Option Runtime.AgentRun) where
  members : ∀ i, i ∈ wit.history.members ↔ ∃ run, runs i = some run
  settings : ∀ i run, runs i = some run →
    run.dispatch.host.agentSignifier = i ∧
    Platform.ofSettings run.dispatch.host.agent = platform ∧
    run.dispatch.host.agentCanSuspend = wit.schedule.canBlock i
  logs : Nat → List Runtime.MemoryEntry
  operational : ∀ i, (logs i).filter operationalEntry = Runtime.logsOf runs i
  generated : Runtime.Generated x logs
  growth : Runtime.Growth.Valid x runs logs
  uniqueCreator : ∀ a b r s block, runs a = some r → runs b = some s →
    r.created block → s.created block → a = b
  capacities : ∀ a b r s block i j, runs a = some r → runs b = some s →
    r.finish.sharedBlocks block = some i → s.finish.sharedBlocks block = some j → i = j
  bounds : ∀ e region, (x.event e).region = some region →
    ∃ run cap, runs (x.agent e) = some run ∧ run.finish.sharedBlocks region.block = some cap ∧
      region.start + region.size ≤ cap

namespace CompletedRuns

variable {x : Execution E} {wit : ExecutionWitness x} {platform runs}

theorem runtimeLogs {logs} (generated : Runtime.Generated x logs)
    (noHost : ∀ e, x.event e ≠ .host) (i : Nat) :
    (logs i).filter operationalEntry = logs i := by
  apply List.filter_eq_self.mpr
  intro m hm
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨e,_,_,he,_⟩ := generated.emitted i j m hj
  unfold operationalEntry
  rw [← he]
  cases eq : x.event e <;> try rfl
  exact False.elim (noHost e eq)

theorem validRuns (joint : CompletedRuns wit platform runs) (noHost : ∀ e, x.event e ≠ .host) :
    Runtime.ValidRuns x runs := by
  have same : joint.logs = Runtime.logsOf runs :=
    funext fun i => (runtimeLogs joint.generated noHost i).symm.trans (joint.operational i)
  exact ⟨same ▸ joint.generated,wit.valid,same ▸ joint.growth,joint.uniqueCreator,joint.capacities,joint.bounds⟩

def ofValidRuns (wit : ExecutionWitness x) (v : Runtime.ValidRuns x runs)
    (noHost : ∀ e, x.event e ≠ .host)
    (members : ∀ i, i ∈ wit.history.members ↔ ∃ run, runs i = some run)
    (settings : ∀ i run, runs i = some run →
      run.dispatch.host.agentSignifier = i ∧
      Platform.ofSettings run.dispatch.host.agent = platform ∧
      run.dispatch.host.agentCanSuspend = wit.schedule.canBlock i) : CompletedRuns wit platform runs :=
  ⟨members,settings,Runtime.logsOf runs,runtimeLogs v.generated noHost,v.generated,v.growth,
    v.uniqueCreator,v.capacities,v.bounds⟩

theorem chosen_read (joint : CompletedRuns wit platform runs) {e : E} {n bs}
    (choice : (wit.history.atTime n).hasChoice e bs) :
    ∃ run m, runs (x.agent e) = some run ∧ m ∈ run.finish.memoryEvents ∧
      m.event = x.event e ∧ m.chosen = bs ∧ x.valueOfRead e bs := by
  obtain ⟨_,read,rfl⟩ := (wit.history.choices n e bs).mp choice
  obtain ⟨m,hm,he,hc⟩ := joint.generated.covered e
  have reads : m.event.reads := he ▸ read
  have present : m ∈ Runtime.logsOf runs (x.agent e) := by
    rw [← joint.operational]
    refine List.mem_filter.mpr ⟨List.mem_of_getElem? hm,?_⟩
    unfold operationalEntry
    cases eq : m.event <;> try rfl
    rw [eq] at reads
    contradiction
  unfold Runtime.logsOf at present
  split at present
  · contradiction
  · rename_i run hr
    exact ⟨run,m,hr,present,he.symm,(hc reads).symm,wit.choice_composed choice⟩
end CompletedRuns

/-- Specialization of a joint witness to one cluster of a world. The
start and finish refer to the local snapshots of the respective runs;
the other clusters can continue executing independently. -/
structure CompletedCluster (w : World A C V) (c : C) where
  wit : ExecutionWitness (w.graph c)
  sameHistory : wit.history = w.history c
  runs : Nat → Option Runtime.AgentRun
  complete : CompletedRuns wit (w.groups.platform c) runs
  localRuns : ∀ a run, w.groups.cluster a = c → runs (w.groups.signifier a) = some run →
    run.start = (w.state 0 a).heap ∧ ∃ n, run.finish = (w.state n a).heap

/-- At program level, quantify over all its executions, allowing different
occurrence types. Existence and sequential consistency of whole programs
are distinct proof obligations, not premises of this definition. -/
def ProgramRaceFree (generates : (E : Type) → Execution E → Prop) :=
  ∀ E x, generates E x → Nonempty (ExecutionWitness x) → x.raceFree

end Ecma262.Memory
