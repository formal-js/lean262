import Ecma262.Runtime.WaitCorrespondence
import Ecma262.Runtime.WaitDelivery.Foreign

namespace Checks.WaitCorrespondence
open Ecma262 Runtime Memory Memory.Waiters Runtime.WaitCorrespondence
open Runtime.WaitDelivery (handoff parked acquired removed posted released record)
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

/- The waiting agent registers a promise and the notifying agent contends
for the same lock, then removes and enqueues it. Three Synchronize events
occur, two on the notifying agent. A final dequeue consumes the job on
the owner. These are the protocol commands, abstracting from object setup. -/
inductive EventId where | release | grant | finish
  deriving DecidableEq
open EventId

def owner : EventId → Nat | release => 0 | _ => 1
def idx : EventId → Nat | finish => 1 | _ => 0
def rank : EventId → Nat | release => 0 | grant => 1 | finish => 2

def graph : Execution EventId where
  event _ := .synchronize
  agent := owner
  index := idx
  unique := by intro a b; cases a <;> cases b <;> decide
  initial := by
    intro e n lt
    cases e <;> simp [idx] at lt
    exact ⟨grant,rfl,lt.symm⟩
  agentSync a b := a = release ∧ b = grant
  syncTypes := fun _ _ _ => ⟨rfl,rfl⟩
  hostSync _ _ := False
  sources _ := []
  chosen _ := []

theorem increasing {a b} (ord : graph.agentOrder a b) : rank a < rank b := by
  cases a <;> cases b <;> simp [Execution.agentOrder,graph,idx,owner,rank] at *

theorem transitive {R : Rel EventId} (ordered : ∀ {a b}, R a b → rank a < rank b)
    {a b} (path : Path R a b) : rank a < rank b := by
  induction path with
  | edge h => exact ordered h
  | trans _ _ l r => exact Nat.lt_trans l r

theorem after {a b} (path : graph.hb a b) : rank a < rank b := by
  apply transitive _ path
  rintro a b (ao|((⟨rd,_⟩|⟨rfl,rfl⟩|bad))|⟨init,_⟩)
  · exact increasing ao
  · exact False.elim rd.1
  · exact Nat.zero_lt_one
  · contradiction
  · contradiction

theorem valid : graph.Valid where
  sourcesOk := fun _ _ read => False.elim read
  hostOk := ⟨⟨fun _ => id,fun _ _ _ no => no.elim⟩,fun _ _ no => no.elim,by
    intro a path
    exact Nat.lt_irrefl _ (transitive (fun h => increasing (h.resolve_left id)) path)⟩
  order := ⟨fun _ h => Nat.lt_irrefl _ (after h),fun _ _ _ l r => .trans l r⟩
  chosenOk := fun _ read => False.elim read
  coherence := fun _ _ _ _ read => False.elim read
  tear := fun _ _ _ no => False.elim no
  sequential := by
    refine ⟨fun a b => rank a < rank b,
      ⟨⟨fun _ => Nat.lt_irrefl _,fun _ _ _ => Nat.lt_trans⟩,?_⟩,
      fun _ _ => after,fun _ _ source => False.elim source.1,fun _ wr => False.elim wr⟩
    intro a b ne
    cases a <;> cases b <;> first | contradiction | decide

def blank : CandidateExecution EventId := .initial [0,1]
def first := blank.append 0 release none none
def second := first.append 1 grant (some release) none
def third := second.append 1 finish none none
def snapshot : Nat → CandidateExecution EventId
  | 0 | 1 | 2 | 3 => blank
  | 4 => first
  | 5 | 6 | 7 => second
  | _ => third

theorem historyStep (n : Nat) : RecordStep graph (snapshot n) (snapshot (n+1)) := by
  match n with
  | 0 | 1 | 2 | 5 | 6 | n+8 => exact .idle
  | 3 =>
    refine .emit (e := release) (prev := none) (choice := none) (c := blank) ?_
    constructor <;>
      simp [blank,CandidateExecution.initial,CandidateExecution.eventSet,graph,owner,idx,Event.reads]
  | 4 =>
    refine .emit (e := grant) (prev := some release) (choice := none) (c := first) ?_
    constructor <;>
      simp [first,blank,CandidateExecution.initial,CandidateExecution.eventSet,
        CandidateExecution.append,CandidateExecution.extend,graph,owner,idx,Event.reads]
  | 7 =>
    refine .emit (e := finish) (prev := none) (choice := none) (c := second) ?_
    constructor <;>
      simp [second,first,blank,CandidateExecution.initial,CandidateExecution.eventSet,
        CandidateExecution.append,CandidateExecution.extend,graph,owner,idx,Event.reads]

def history : Memory.History graph where
  members := [0,1]
  distinct := by decide
  atTime := snapshot
  start := rfl
  step := historyStep
  covers := by
    intro e
    refine ⟨8,?_⟩
    cases e <;> simp [snapshot,third,second,first,blank,CandidateExecution.initial,
      CandidateExecution.eventSet,CandidateExecution.append,CandidateExecution.extend]
  pairs := by
    intro e f
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨5,_,.tail _ (.head _),.head _⟩
    · rintro ⟨n,pair⟩
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | m+8 =>
        simp [snapshot,third,second,first,blank,CandidateExecution.initial,
          CandidateExecution.agentSync,CandidateExecution.append,CandidateExecution.extend] at pair <;>
        exact pair

def key : Memory.Waiters.Key := ⟨0,0⟩
def cap : PromiseCapability := ⟨⟨1⟩,⟨2⟩,⟨3⟩⟩
def w := record 0 cap

def s0 : State := {}
def s1 := s0.enterCriticalSection 0 0 key
def s2 := s1.addWaiter key w
def s3 := parked 0 0 key cap
def s4 := acquired 0 0 key cap
def s5 := removed 0 0 key cap
def s6 := posted 0 0 key cap
def s7 := released 0 0 key cap
def s8 := {s7 with jobs := State.modify s7.jobs 0 []}

theorem firstEnter : Step 0 0 false s0 (.enter key) s1 () false :=
  .enter rfl ⟨fun _ => by simp [s0,State.owner,State.owners],rfl⟩ (by intros _ mem; cases mem)
theorem add : Step 0 0 false s1 (.add key w) s2 () false :=
  .add ⟨rfl,rfl⟩ (by intros _ mem; cases mem)
theorem releaseFirst : Step 0 0 false s2 (.leave key) s3 () true :=
  .leave ⟨rfl,rfl⟩ rfl (by intros _ mem; cases mem)
theorem pick : Step 0 1 false s7 .dequeue s8 (cap,.ok) false :=
  .dequeue (before := []) (after := []) (WaitDelivery.released_idle 0).1
    (WaitDelivery.released_idle 0).2 rfl

def item (i : Nat) {α} (op : Op α) (out : α) (before after : State) (flag : Bool) : Entry :=
  ⟨i,α,op,out,before,after,flag⟩

def acquire0 := item 0 (.enter key) () s0 s1 false
def install := item 0 (.add key w) () s1 s2 false
def unlock := item 0 (.leave key) () s2 s3 true
def acquire1 := item 0 (.enter key) () s3 s4 true
def remove := item 1 (.removeMany key none) [w] s4 s5 false
def send := item 1 (.notify key w) (.enqueue 0 cap .ok) s5 s6 false
def unlock1 := item 1 (.leave key) () s6 s7 true
def receive := item 1 .dequeue (cap,.ok) s7 s8 false

def sync : MemoryEntry := ⟨.synchronize,[]⟩
def logs : Nat → List MemoryEntry | 0 => [sync] | 1 => [sync,sync] | _ => []
def entries0 := [acquire0,install,unlock,receive]
def entries1 := [acquire1,remove,send,unlock1]

def task0 : Program (PromiseCapability × Result) := do
  Program.issue (.waiter (.enter key))
  Program.issue (.waiter (.add key w))
  Program.issue (.waiter (.leave key))
  Program.issue (.waiter .dequeue)
def task1 : Program Unit := do
  Program.issue (.waiter (.enter key))
  let _ ← Program.issue (.waiter (.removeMany key none))
  let _ ← Program.issue (.waiter (.notify key w))
  Program.issue (.waiter (.leave key))

def dispatch (r : Realm) (a : Nat) :=
  ecmaDispatch r {} {agentSignifier := a,agentCanSuspend := false}

def fresh : Heap := {objects := fun _ => none,envs := fun _ => none}
def final0 := {fresh with waiters := s8,memoryEvents := logs 0}
def final1 := {fresh with waiters := s7,memoryEvents := logs 1}

theorem cons {r : Realm} {a : Nat} {h f : Heap} {α β : Type} {op : Op α}
    {k : Outcome α → Program β} {before after : State} {out flag ans log}
    (others : Access false a op h.waiters before)
    (step : Step a h.memoryEvents.length false before op after out flag)
    (tail : Recording.Runs @observe (dispatch r a)
      {h with waiters := after,memoryEvents := if flag then h.memoryEvents ++ [sync] else h.memoryEvents}
      (k (.ok out)) f ans log) :
    Recording.Runs @observe (dispatch r a) h (.step (.waiter op) k) f ans
      (item h.memoryEvents.length op out before after flag :: log) :=
  .step (waiter others step) tail

theorem operate0 (r : Realm) :
    Recording.Runs @observe (dispatch r 0) fresh task0 final0 (.ok (cap,.ok)) entries0 := by
  refine cons (.localStep trivial) firstEnter ?_
  refine cons (.localStep ⟨rfl,rfl⟩) add ?_
  refine cons (.localStep trivial) releaseFirst ?_
  exact cons (.cluster rfl (WaitDelivery.interleave 0 0 key cap)) pick .done

theorem operate1 (r : Realm) :
    Recording.Runs @observe (dispatch r 1) fresh task1 final1 (.ok ()) entries1 := by
  have prior : Interleave 1 s0 s3 :=
    .next (by decide) (by trivial) firstEnter (.next (by decide) (by exact ⟨rfl,rfl⟩) add
      (.next (by decide) (by trivial) releaseFirst .refl))
  have hf := handoff 0 0 key cap false
  refine cons (.cluster rfl prior) hf.enter ?_
  refine cons (.localStep trivial) hf.take ?_
  refine cons (.localStep trivial) hf.post ?_
  exact cons (.localStep trivial) hf.leave .done

def busy : Nat → Option Memory.Waiters.Key := fun a => if a = 1 then some key else none

def cluster : Nat → Scheduled
  | 0 => {}
  | 1 => ⟨s1,fun _ => none⟩
  | 2 => ⟨s1,busy⟩
  | 3 => ⟨s2,busy⟩
  | 4 => ⟨s3,busy⟩
  | 5 => ⟨s4,fun _ => none⟩
  | 6 => ⟨s5,fun _ => none⟩
  | 7 => ⟨s6,fun _ => none⟩
  | 8 => ⟨s7,fun _ => none⟩
  | _ => ⟨s8,fun _ => none⟩

def todo (n : Nat) : Remaining
  | 0 => match n with
    | 0 => entries0
    | 1 | 2 => [install,unlock,receive]
    | 3 => [unlock,receive]
    | 4 | 5 | 6 | 7 | 8 => [receive]
    | _ => []
  | 1 => match n with
    | 0 | 1 | 2 | 3 | 4 => entries1
    | 5 => [remove,send,unlock1]
    | 6 => [send,unlock1]
    | 7 => [unlock1]
    | _ => []
  | _ => []

private theorem fixed {s : State}
    (syncs : s.syncs.map (project logs) = s.syncs)
    (edges : s.edges.map (fun e => (project logs e.1,project logs e.2)) = s.edges)
    (lists : ∀ k, (s.lists k).mostRecentLeaveEvent.map (project logs) =
      (s.lists k).mostRecentLeaveEvent) : reindex logs s = s := by
  unfold reindex
  simp only [syncs,edges,lists]

private theorem same (n : Nat) : reindex logs (cluster n).cluster = (cluster n).cluster := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | m+9 =>
    refine fixed rfl rfl ?_
    intro loc
    by_cases eq : loc = key
    · subst loc; rfl
    · simp [cluster,s0,s1,s2,s3,s4,s5,s6,s7,s8,parked,acquired,removed,posted,released,
        State.enterCriticalSection,State.addWaiter,State.setWaiters,State.removeWaiters,
        State.leaveCriticalSection,State.modify,State.popNotification,State.enqueue,eq] <;> rfl

def Next (n : Nat) :=
  Advance logs (Positioned history n) (fun _ => false) (fun _ => 0)
    (cluster n) (todo n) (cluster (n+1)) (todo (n+1))

theorem advance {n a i : Nat} {α : Type} {op : Op α} {out : α} {flag : Bool}
    (step : Step a i false (cluster n).cluster op (cluster (n+1)).cluster out flag)
    (can : (cluster n).waiting a = none ∨
      ∃ k, (cluster n).waiting a = some k ∧ op.acquires = some k)
    (valid : Op.protocol a op) (clock : ∀ t, op.sampled = some t → t = 0)
    (pos : Positioned history n a i)
    (head : todo n a = item (project logs ⟨a,i⟩).index op out (cluster n).cluster
      (cluster (n+1)).cluster flag :: todo (n+1) a)
    (tail : todo (n+1) = fun b => if b = a then todo (n+1) a else todo n b)
    (reset : (cluster (n+1)).waiting = State.modify (cluster n).waiting a none) : Next n := by
  have front : todo n a = projected logs a i op out (cluster n).cluster (cluster (n+1)).cluster flag ::
      todo (n+1) a := by rw [projected,same,same]; exact head
  have go := Advance.run (logs := logs) (canBlock := fun _ => false) (clock := fun _ => 0)
    (s := cluster n) can valid clock pos step front
  rw [← reset,← tail] at go
  exact go

theorem steps (n : Nat) : Next n := by
  have hf := handoff 0 0 key cap false
  match n with
  | 0 =>
    refine advance (n := 0) firstEnter (.inl rfl) trivial (by intros; contradiction) ⟨_,.head _,rfl,rfl⟩ rfl ?_ ?_
    all_goals funext a; match a with | 0 | 1 | k+2 => rfl
  | 1 =>
    exact .contention (a := 1) (k := key) (e := acquire1) (i := 0)
      rfl ⟨fun j => by change s1.owner j ≠ some 1; simp [s1,s0,State.owner,
        State.enterCriticalSection,State.owners,State.modify],
        trivial⟩ rfl ⟨_,.tail _ (.head _),rfl,rfl⟩ rfl rfl rfl
  | 2 =>
    refine advance (n := 2) add (.inl rfl) ⟨rfl,rfl⟩ (by intros; contradiction) ⟨_,.head _,rfl,rfl⟩ rfl ?_ ?_
    all_goals funext a; match a with | 0 | 1 | k+2 => rfl
  | 3 =>
    refine advance (n := 3) releaseFirst (.inl rfl) trivial (by intros; contradiction) ⟨_,.head _,rfl,rfl⟩ rfl ?_ ?_
    all_goals funext a; match a with | 0 | 1 | k+2 => rfl
  | 4 =>
    refine advance (n := 4) hf.enter (.inr ⟨key,rfl,rfl⟩) trivial (by intros; contradiction) ⟨_,.tail _ (.head _),rfl,rfl⟩ rfl ?_ ?_
    all_goals funext a; match a with | 0 | 1 | k+2 => rfl
  | 5 =>
    refine advance (n := 5) hf.take (.inl rfl) trivial (by intros; contradiction) ⟨_,.tail _ (.head _),rfl,rfl⟩ rfl ?_ ?_
    all_goals funext a; match a with | 0 | 1 | k+2 => rfl
  | 6 =>
    refine advance (n := 6) hf.post (.inl rfl) trivial (by intros; contradiction) ⟨_,.tail _ (.head _),rfl,rfl⟩ rfl ?_ ?_
    all_goals funext a; match a with | 0 | 1 | k+2 => rfl
  | 7 =>
    refine advance (n := 7) hf.leave (.inl rfl) trivial (by intros; contradiction) ⟨_,.tail _ (.head _),rfl,rfl⟩ rfl ?_ ?_
    all_goals funext a; match a with | 0 | 1 | k+2 => rfl
  | 8 =>
    refine advance (n := 8) pick (.inl rfl) trivial (by intros; contradiction) ⟨_,.head _,rfl,rfl⟩ rfl ?_ ?_
    all_goals funext a; match a with | 0 | 1 | k+2 => rfl
  | m+9 =>
    have next : todo (m+9+1) = todo (m+9) := by
      funext a
      match a with | 0 | 1 | k+2 => rfl
    unfold Next
    rw [next]
    exact .idle

def schedule : Schedule where
  canBlock := fun _ => false
  clock := fun _ _ => ⟨0,by decide⟩
  state := cluster
  start := rfl
  tick := fun n => (steps n).tick
  fair := by
    intro n a k pending
    match n with
    | 0 | 1 | 5 | 6 | 7 | 8 | m+9 => contradiction
    | 2 | 3 | 4 => exact ⟨5,by decide,rfl⟩

private theorem enumerate (p : EventId → Prop) :
    (∃ e, p e) ↔ p release ∨ p grant ∨ p finish := by
  constructor
  · rintro ⟨_|_|_,h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (h|h|h) <;> exact ⟨_,h⟩

def points : Nat → List Sync
  | 0 | 1 | 2 | 3 => []
  | 4 => [⟨0,0⟩]
  | 5 | 6 | 7 => [⟨0,0⟩,⟨1,0⟩]
  | _ => [⟨0,0⟩,⟨1,0⟩,⟨1,1⟩]

def edges : Nat → List (Sync × Sync)
  | 0 | 1 | 2 | 3 | 4 => []
  | _ => [(⟨0,0⟩,⟨1,0⟩)]

theorem syncs (n : Nat) : (schedule.state n).cluster.syncs = points n ∧
    (schedule.state n).cluster.edges = edges n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | m+9 => exact ⟨rfl,rfl⟩

def witness : ExecutionWitness graph where
  history := history
  valid := valid
  host := fun _ _ bad => bad.elim
  aligned := fun _ _ _ bad => bad.elim
  schedule := schedule
  syncs := by
    intro n ref
    rw [(syncs n).1,enumerate]
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | m+8 =>
      simp [history,snapshot,third,second,first,blank,CandidateExecution.initial,
        CandidateExecution.eventSet,CandidateExecution.append,CandidateExecution.extend,
        eventRef,graph,owner,idx,points,eq_comm]
  edges := by
    intro n pair
    rw [(syncs n).2]
    simp only [enumerate]
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | m+8 =>
      simp [history,snapshot,third,second,first,blank,CandidateExecution.initial,
        CandidateExecution.agentSync,CandidateExecution.append,CandidateExecution.extend,
        eventRef,graph,owner,idx,edges,eq_comm]

def receiver (r : Realm) : AgentRun :=
  ⟨_,dispatch r 0,fresh,final0,task0,.ok (cap,.ok),rfl,rfl,(operate0 r).erase⟩

def sender (r : Realm) : AgentRun :=
  ⟨_,dispatch r 1,fresh,final1,task1,.ok (),rfl,rfl,(operate1 r).erase⟩

def participants (r : Realm) : Nat → Option AgentRun
  | 0 => some (receiver r)
  | 1 => some (sender r)
  | _ => none

theorem generated : Runtime.Generated graph logs where
  emitted := by
    intro a i m hit
    match a,i with
    | 0,0 => cases hit; exact ⟨release,rfl,rfl,rfl,fun _ => rfl⟩
    | 1,0 => cases hit; exact ⟨grant,rfl,rfl,rfl,fun _ => rfl⟩
    | 1,1 => cases hit; exact ⟨finish,rfl,rfl,rfl,fun _ => rfl⟩
    | 0,k+1 | 1,k+2 | k+2,_ => contradiction
  covered := by
    intro e
    cases e <;> exact ⟨sync,rfl,rfl,fun _ => rfl⟩

theorem slots (r : Realm) (a : Nat) (run : AgentRun) (live : participants r a = some run) :
    run.start.sharedBlocks = run.finish.sharedBlocks ∧ run.finish.growthCalls = [] ∧
      run.finish.sharedBlocks = fun _ => none := by
  match a with
  | 0 | 1 => cases live; exact ⟨rfl,rfl,rfl⟩
  | n+2 => contradiction

def joint (r : Realm) : CompletedRuns witness (Platform.ofSettings {}) (participants r) where
  members := by
    intro i
    change i ∈ [0,1] ↔ _
    match i with
    | 0 | 1 | k+2 => simp [participants]
  settings := by
    intro a run live
    match a with
    | 0 | 1 => cases live; exact ⟨rfl,rfl,rfl⟩
    | k+2 => contradiction
  logs := logs
  operational := by intro a; match a with | 0 | 1 | k+2 => rfl
  generated := generated
  growth := Growth.noHooks _ valid (fun a run live => (slots r a run live).2.1)
  uniqueCreator := by
    intro a b u v block left _ made _
    have hit := made.2
    rw [(slots r a u left).2.2] at hit
    contradiction
  capacities := by
    intro a b u v block i j left _ hit _
    rw [(slots r a u left).2.2] at hit
    contradiction
  bounds := by intros; contradiction

def together (r : Realm) : Corresponds (joint r) where
  pending := todo
  absent := by
    intro a missing
    match a with | 0 | 1 => contradiction | n+2 => rfl
  recorded := by
    intro a run live
    match a with
    | 0 => cases live; exact ⟨rfl,operate0 r⟩
    | 1 => cases live; exact ⟨rfl,operate1 r⟩
    | n+2 => contradiction
  step := steps
  complete := by intro a; exact ⟨9,by match a with | 0 | 1 | n+2 => rfl⟩

theorem contention (r : Realm) :
    let c := together r
    (∃ m e, 2 ≤ m ∧ (c.queue 1).performs m e ∧ e.operation.acquires = some key ∧
      c.pending 2 1 = e :: c.pending (m+1) 1 ∧ (schedule.state (m+1)).waiting 1 = none) ∧
    (c.queue 0).performs 3 unlock ∧ (c.queue 1).performs 4 acquire1 ∧
    (c.queue 1).performs 6 send ∧ (c.queue 0).performs 8 receive ∧
    graph.agentSync release grant ∧ graph.hb release grant ∧
    final0.waiters.jobs 0 = [] := by
  intro c
  have start : (c.queue 1).performs 4 acquire1 := rfl
  obtain ⟨_,p,q,l,same,pos,edge,hb⟩ :=
    c.release_acquire start (k := key) rfl (prev := ⟨0,0⟩) rfl
  obtain ⟨rfl,rfl⟩ := edge
  exact ⟨c.eventually_acquires (n := 2) (a := 1) (k := key) rfl,rfl,start,rfl,rfl,⟨rfl,rfl⟩,hb,rfl⟩

/-- A non-emitting notification cannot be omitted. There is exactly
one scheduled invocation at this ordinal, regardless of repeated keys. -/
theorem notification (r : Realm) :
    let c := together r
    (∃ n, (c.queue 1).performs n send ∧ (c.queue 1).ordinal n = 2 ∧
      ∀ m f, (c.queue 1).performs m f → (c.queue 1).ordinal m = 2 → m = n ∧ f = send) ∧
    (∃ a e run, (c.queue a).performs 6 e ∧ participants r a = some run ∧ Invoked run.dispatch e ∧
      (c.pending 0 a)[(c.queue a).ordinal 6]? = some e) := by
  intro c
  refine ⟨c.coverage rfl,c.no_phantom ?_⟩
  intro same
  have eq := congrArg (fun s => s.jobs 0) same
  contradiction

/-- Reconstruct the actual sender's interference at the very first
acquisition and the owner's interference across the enqueue. The idle
contention tick does not contribute a spurious command. -/
theorem projected (r : Realm) :
    let c := together r
    Interleave 1 {} acquire1.before ∧
    Access false 0 receive.operation unlock.after receive.before ∧
    (∃ n e run, (c.queue 1).performs n e ∧ e.emit = true ∧
      e.index = 0 ∧ participants r 1 = some run ∧ Invoked run.dispatch e) := by
  intro c
  exact ⟨c.first (n := 4) (e := acquire1) (a := 1) rfl rfl,
    c.access (n := 3) (m := 8) (e := unlock) (f := receive) (a := 0) rfl rfl rfl,
    c.caused (f := grant) rfl⟩

end Checks.WaitCorrespondence
