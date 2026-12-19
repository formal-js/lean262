import Ecma262.Memory.Agents
import Checks.Atomics

namespace Checks.Agents

open Ecma262 Ecma262.Runtime Ecma262.Memory
set_option maxRecDepth 4096

/- A concrete run creates a shared block, records the initialization
write, and reads the byte. Use the very same graph as the Runtime proof. -/
namespace ByteRun
open Checks.Atomics

def start : CandidateExecution Bool := .initial [0]
def written := start.append 0 false none none
def finalRecord := written.append 0 true none (some [0])

theorem writeReady : start.Ready execution false none none where
  member := ⟨⟨0,[],[]⟩,.head _,rfl⟩
  next := by simp [start,CandidateExecution.initial,execution]
  fresh := CandidateExecution.initial_no_events _ _
  predecessor := by simp
  read := by simp [execution,initEvent,Event.reads]
  size := by simp [execution,initEvent,Event.reads]

theorem readReady : written.Ready execution true none (some [0]) where
  member := ⟨⟨0,[false],[]⟩,.head _,rfl⟩
  next := by
    intro r hr _
    change r ∈ [⟨0,[false],[]⟩] at hr
    obtain rfl := List.mem_singleton.mp hr
    rfl
  fresh := by rw [written, show 0 = execution.agent false from rfl,
    CandidateExecution.append_events writeReady]; simp [start,CandidateExecution.initial_no_events]
  predecessor := by simp
  read := by simp [execution,readEvent,Event.reads,eq_comm]
  size := by
    intro r region _
    change some location = some r at region
    cases region
    rfl

def atTime : Nat → CandidateExecution Bool
  | 0 => start
  | 1 => written
  | _+2 => finalRecord

theorem no_pairs (n : Nat) (e f : Bool) : ¬(atTime n).agentSync e f := by
  match n with
  | 0 | 1 | _+2 => simp [atTime, CandidateExecution.agentSync, finalRecord, written,
      start,CandidateExecution.initial,CandidateExecution.append,CandidateExecution.extend]

def history : History execution where
  members := [0]
  distinct := by decide
  atTime := atTime
  start := rfl
  step := by
    intro n
    match n with
    | 0 => exact .emit writeReady
    | 1 => exact .emit readReady
    | _+2 => exact .idle
  covers := by
    intro e
    refine ⟨2,⟨0,[false,true],[]⟩,.head _,?_⟩
    cases e <;> decide
  pairs := by intro e f; simp [execution,no_pairs]

def idle : Memory.Waiters.Schedule where
  canBlock := fun _ => true
  clock := fun _ _ => ⟨0,by decide⟩
  state := fun _ => {}
  start := rfl
  tick := fun _ => .idle
  fair := by simp

def witness : ExecutionWitness execution where
  history := history
  valid := valid
  host := by simp [Execution.hostSpecific,execution]
  aligned := by
    intro e r region _ _
    cases e <;> change some location = some r at region <;> cases region <;> rfl
  schedule := idle
  syncs := by
    intro n ref
    have noSync : ∀ e, execution.event e ≠ .synchronize := by
      intro e
      cases e <;> intro h <;> contradiction
    simp [idle,noSync]
  edges := by simp [idle,history,no_pairs]

def joint (δ : Dispatch) : CompletedRuns witness (Platform.ofSettings {}) (participating δ) :=
  .ofValidRuns witness (generated δ) (by intro e; cases e <;> intro h <;> contradiction)
    (by intro i; simp [witness,history,participating])
    (by
      intro i r h
      cases i <;> simp [participating] at h
      subst r
      exact ⟨rfl,rfl,rfl⟩)

theorem choice (δ : Dispatch) :
    ∃ run m, participating δ 0 = some run ∧ m ∈ run.finish.memoryEvents ∧
      m.event = readEvent ∧ m.chosen = [0] ∧ execution.valueOfRead true [0] :=
  (joint δ).chosen_read (e := true) (n := 2) (bs := [0]) (.head _)

theorem no_early_choice : ¬(history.atTime 1).hasChoice true [0] := by
  intro h
  exact readReady.fresh ((history.choices 1 _ _).mp h).1

theorem recorded_in_order : execution.agentOrder false true :=
  (history.agentOrder_iff _ _).mpr
    ⟨2,⟨0,[false,true],[]⟩,.head _,0,1,rfl,rfl,by decide⟩

end ByteRun

namespace Lock
open Memory.Waiters

inductive Occurrence where
  | release | acquire | last
  deriving DecidableEq
open Occurrence

def rank : Occurrence → Nat
  | release => 0
  | acquire => 1
  | last => 2

def graph : Execution Occurrence where
  event := fun _ => .synchronize
  agent := fun e => if e = release then 0 else 1
  index := fun e => if e = last then 1 else 0
  unique := by intro a b; cases a <;> cases b <;> decide
  initial := by
    intro a i hi
    cases a <;> simp at hi
    exact ⟨acquire,rfl,hi.symm⟩
  agentSync := fun a b => a = release ∧ b = acquire
  syncTypes := by simp
  hostSync := fun _ _ => False
  sources := fun _ => []
  chosen := fun _ => []

theorem ordered {a b} (h : graph.hb a b) : rank a < rank b := by
  apply graph.hb_least (fun i j => rank i < rank j) _ _ _ (fun _ _ _ => Nat.lt_trans) h
  · intro i j
    cases i <;> cases j <;> simp [Execution.agentOrder, graph, rank]
  · intro i j
    simp [Execution.synchronizes,Execution.readsFrom,graph,Event.reads]
    rintro rfl rfl
    decide
  · intro _ _ h; contradiction

theorem valid : graph.Valid where
  sourcesOk := by intro _ _ h; contradiction
  hostOk := by
    refine ⟨⟨by simp [graph],by simp [graph]⟩,by simp [graph],?_⟩
    intro a h
    have sub : ∀ i j, Path (fun u v => graph.hostSync u v ∨ graph.agentOrder u v) i j →
        graph.hb i j := by
      intro i j p
      induction p with
      | edge p => exact .edge (.inl (p.resolve_left fun h => h))
      | trans _ _ u v => exact .trans u v
    exact Nat.lt_irrefl _ (ordered (sub a a h))
  order := ⟨fun _ h => Nat.lt_irrefl _ (ordered h), fun _ _ _ => Path.trans⟩
  chosenOk := by intro _ h; contradiction
  coherence := by intro _ _ _ _ h; contradiction
  tear := by intro _ _ _ h; contradiction
  sequential := by
    refine ⟨fun a b => rank a < rank b,⟨⟨fun _ => Nat.lt_irrefl _,fun _ _ _ =>
      Nat.lt_trans⟩,?_⟩,fun _ _ => ordered,?_,?_⟩
    · intro a b; cases a <;> cases b <;> decide
    · intro a b h; exact False.elim h.1
    · intro a h; contradiction

def start : CandidateExecution Occurrence := .initial [0,1]
def released := start.append 0 release none none
def acquired := released.append 1 acquire (some release) none
def finished := acquired.append 1 last none none

theorem releaseStep : RecordStep graph start released := by
  refine .emit (e := release) (prev := none) (choice := none)
    ⟨⟨⟨0,[],[]⟩,.head _,rfl⟩,?_,CandidateExecution.initial_no_events _ _,?_,?_,?_⟩
  all_goals simp [start,CandidateExecution.initial,graph,Event.reads,Event.region]

theorem acquireStep : RecordStep graph released acquired := by
  refine .emit (e := acquire) (prev := some release) (choice := none)
    ⟨⟨⟨1,[],[]⟩,.tail _ (.head _),rfl⟩,?_,?_,?_,?_,?_⟩
  all_goals simp [released,start,CandidateExecution.initial,CandidateExecution.append,
    CandidateExecution.extend,CandidateExecution.eventSet,graph,Event.reads,Event.region]

theorem finalStep : RecordStep graph acquired finished := by
  refine .emit (e := last) (prev := none) (choice := none)
    ⟨⟨⟨1,[acquire],[(release,acquire)]⟩,.tail _ (.head _),rfl⟩,?_,?_,?_,?_,?_⟩
  all_goals simp [acquired,released,start,CandidateExecution.initial,CandidateExecution.append,
    CandidateExecution.extend,CandidateExecution.eventSet,graph,Event.reads,Event.region]

def records : Nat → CandidateExecution Occurrence
  | 0 | 1 => start
  | 2 => released
  | 3 => acquired
  | _+4 => finished

theorem pairs (n : Nat) (e f : Occurrence) :
    (records n).agentSync e f ↔ 3 ≤ n ∧ e = release ∧ f = acquire := by
  match n with
  | 0 | 1 | 2 | 3 | _+4 =>
    simp [records,finished,acquired,released,start,CandidateExecution.initial,
      CandidateExecution.agentSync,CandidateExecution.append,CandidateExecution.extend]

def history : History graph where
  members := [0,1]
  distinct := by decide
  atTime := records
  start := rfl
  step := by
    intro n
    match n with
    | 0 => exact .idle
    | 1 => exact releaseStep
    | 2 => exact acquireStep
    | 3 => exact finalStep
    | _+4 => exact .idle
  covers := by
    intro e
    refine ⟨4,?_⟩
    cases e <;> simp [records,finished,acquired,released,start,CandidateExecution.initial,
      CandidateExecution.eventSet,CandidateExecution.append,CandidateExecution.extend]
  pairs := by
    intro e f
    simp only [pairs,exists_and_right]
    exact (and_iff_right (show ∃ n : Nat, 3 ≤ n from ⟨3,by decide⟩)).symm

def key : Waiters.Key := ⟨8,4⟩
def firstIn := ({} : State).enterCriticalSection 0 0 key
def firstOut := firstIn.leaveCriticalSection 0 0 key
def nextIn := firstOut.enterCriticalSection 1 0 key
def nextOut := nextIn.leaveCriticalSection 1 1 key

def states : Nat → State
  | 0 => {}
  | 1 => firstIn
  | 2 => firstOut
  | 3 => nextIn
  | _+4 => nextOut

theorem tick_of_step {op : Op Unit} (protocol : op.protocol a)
    (sampled : op.sampled = none)
    (step : Step a i false s op t () emit) :
    Tick (fun _ => false) (fun _ => 0) {cluster := s} {cluster := t} := by
  have idle : State.modify (fun _ => none) a (none : Option Waiters.Key) = fun _ => none := by
    funext b
    simp [State.modify]
  have h : Tick (fun _ => false) (fun _ => 0) {cluster := s}
      ⟨t,State.modify (fun _ => none) a none⟩ :=
    .run (.inl rfl) protocol (by simp [sampled]) step
  rw [idle] at h
  exact h

def schedule : Schedule where
  canBlock := fun _ => false
  clock := fun _ _ => ⟨0, by decide⟩
  state := fun n => {cluster := states n}
  start := rfl
  fair := by simp
  tick := by
    intro n
    match n with
    | 0 =>
      exact tick_of_step (a := 0) (i := 0) (op := .enter key) trivial rfl
        (.enter rfl ⟨fun _ => by simp [states,State.owner,State.owners],rfl⟩ (by simp [State.Fresh,states]))
    | 1 =>
      exact tick_of_step (a := 0) (i := 0) (op := .leave key) trivial rfl
        (.leave ⟨rfl,rfl⟩ rfl (by simp [State.Fresh,states,firstIn,State.enterCriticalSection]))
    | 2 =>
      refine tick_of_step (a := 1) (i := 0) (op := .enter key) trivial rfl
        (.enter rfl ⟨?_,rfl⟩ ?_)
      · intro k
        by_cases h : k = key <;> simp [h,states,firstOut,firstIn,State.enterCriticalSection,
          State.leaveCriticalSection,State.owner,State.owners,State.modify]
      · change ∀ e ∈ [Sync.mk 0 0], e.agent = 1 → e.index < 0
        simp
    | 3 =>
      refine tick_of_step (a := 1) (i := 1) (op := .leave key) trivial rfl
        (.leave ⟨rfl,rfl⟩ rfl ?_)
      change ∀ e ∈ [Sync.mk 0 0, Sync.mk 1 0], e.agent = 1 → e.index < 1
      simp
    | _+4 => exact .idle

theorem occurrence_cases (p : Occurrence → Prop) :
    (∃ e, p e) ↔ p release ∨ p acquire ∨ p last := by
  constructor
  · rintro ⟨e,he⟩
    cases e <;> simp [he]
  · rintro (h|h|h)
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩

def witness : ExecutionWitness graph where
  history := history
  valid := valid
  host := by simp [Execution.hostSpecific,graph]
  aligned := by intro _ _ _ h; contradiction
  schedule := schedule
  syncs := by
    intro n ref
    match n with
    | 0 | 1 | 2 | 3 | _+4 =>
      simp [schedule,states,nextOut,nextIn,firstOut,firstIn,State.enterCriticalSection,
        State.leaveCriticalSection,State.modify,history,records,finished,
        acquired,released,start,CandidateExecution.initial,CandidateExecution.append,
        CandidateExecution.extend,CandidateExecution.eventSet,graph,eventRef,eq_comm]
  edges := by
    intro n p
    match n with
    | 0 | 1 | 2 | 3 | _+4 =>
      simp [schedule,states,nextOut,nextIn,firstOut,firstIn,State.enterCriticalSection,
        State.leaveCriticalSection,State.modify,history,occurrence_cases,pairs,eventRef,graph,eq_comm]

theorem cross_agent_order : graph.hb release last ∧ ¬graph.hb last release := by
  have sync : graph.hb release acquire :=
    witness.matchesExecution.happensBefore (n := 3) (.head _)
  have localOrder : graph.agentOrder acquire last := ⟨rfl,by decide +kernel⟩
  have before : graph.hb release last := .trans sync (.edge (.inl localOrder))
  exact ⟨before,fun back => witness.valid.order.1 _ (.trans before back)⟩

theorem host_set_distinction :
    finished.hostEventSet graph.event acquire ∧
      (∀ e, graph.event e ≠ .host) ∧ graph.event release = graph.event acquire ∧
      release ≠ acquire := by
  refine ⟨⟨⟨⟨1,[acquire,last],[(release,acquire)]⟩,.tail _ (.head _),.head _⟩,?_⟩,
    fun _ h => by contradiction,rfl,by decide⟩
  exact fun h => Bool.noConfusion h.2

end Lock
variable {A C V : Type} (w : World A C V)

theorem chain_across_lifetimes (s : Scheduling w) (a b c : A)
    (ab : w.groups.canShare a b) (bc : w.groups.canShare b c) (n m : Nat)
    (_dead : s.phase n a = .terminated) (_born : s.phase m c = .active) :
    w.groups.cluster a = w.groups.cluster c ∧ (w.agent n a).platform = (w.agent m c).platform := by
  have same := (w.groups.share ab).trans (w.groups.share bc)
  exact ⟨same,congrArg w.groups.platform same⟩

theorem no_starvation_after (s : Scheduling w) (h : ForwardProgress s) (a : A)
    (dedicated : ∀ b, w.groups.thread a = w.groups.thread b → a = b)
    {n} (available : ∀ m, n ≤ m → s.available m a) (limit : Nat) :
    ∃ m, limit < m ∧ s.evaluates m a := by
  obtain ⟨m,hm,step⟩ := h.dedicated (max n (limit + 1)) a dedicated
    (fun k hk => available k (by omega))
  exact ⟨m,by omega,step⟩

theorem cannot_reset_while_pending (n : Nat) (a : A) (id : ModuleId) (m : ModuleRecord)
    (loaded : (w.state n a).heap.modules id = some m) {i}
    (pending : m.asyncEvaluationOrder = .order i) :
    (w.state n a).heap.moduleOrder ≤ (w.state (n+1) a).heap.moduleOrder := by
  rcases w.counter n a with same|inc|⟨empty,_⟩
  · exact Nat.le_of_eq same.symm
  · omega
  · exact False.elim (empty id m loaded i pending)

theorem no_permanent_partial_deactivation (s : Scheduling w) (embedding : Embedding s)
    (a b : A) (same : w.groups.cluster b = w.groups.cluster a) (n : Nat)
    (active : ∀ m, n ≤ m → s.phase m b = .active) :
    ¬∀ m, n ≤ m → s.phase m a = .deactivated := by
  intro inactive
  obtain ⟨k,hk,off⟩ := embedding.deactivate n a inactive
  exact off k (Nat.le_refl _) b same (active k hk)

end Checks.Agents
