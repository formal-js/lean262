module

public import Ecma262.Runtime.WaitCorrespondence.Order

@[expose] public section

namespace Ecma262.Runtime.WaitCorrespondence
open Memory Memory.Waiters
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {E : Type} {x : Execution E} {wit : ExecutionWitness x}
  {platform : Platform} {runs : Nat → Option AgentRun}

/-- A candidate execution uses the complete EventList, whereas an agent
counts only its operational entries. The map applies also to the leave
event in each WaiterList and to both endpoints of every recorded pair. -/
def project (logs : Nat → List MemoryEntry) (ref : Sync) : Sync :=
  ⟨ref.agent,(((logs ref.agent).take ref.index).filter operationalEntry).length⟩

def reindex (logs : Nat → List MemoryEntry) (s : State) : State :=
  {s with
    lists := fun k => {s.lists k with
      mostRecentLeaveEvent := (s.lists k).mostRecentLeaveEvent.map (project logs)}
    syncs := s.syncs.map (project logs)
    edges := s.edges.map (fun edge => (project logs edge.1,project logs edge.2))}

def projected (logs : Nat → List MemoryEntry) (a i : Nat) {α : Type}
    (op : Op α) (out : α) (s t : State) (flag : Bool) : Entry :=
  ⟨(project logs ⟨a,i⟩).index,α,op,out,reindex logs s,reindex logs t,flag⟩

def Positioned (history : Memory.History x) (n a i : Nat) : Prop :=
  ∃ recd ∈ (history.atTime n).eventsRecords,
    recd.agentSignifier = a ∧ recd.eventList.length = i

abbrev Remaining := Nat → List Entry

/-- A refinement of Tick, carrying all remaining agent instructions.
Contention leaves the invocation outstanding. On acquisition it is the
same invocation, at the same operational position, that is consumed.
No command can be performed on behalf of an absent agent. -/
inductive Advance (logs : Nat → List MemoryEntry) (index : Nat → Nat → Prop)
    (canBlock : Nat → Bool) (clock : Nat → Int) (s : Scheduled) (todo : Remaining) :
    Scheduled → Remaining → Prop
  | idle : Advance logs index canBlock clock s todo s todo
  | contention (available : s.waiting a = none)
      (request : CanRequest s.cluster a k (clock a)) (busy : (s.cluster.owner k).isSome = true)
      (atIndex : index a i) (front : todo a = e :: rest)
      (loc : e.index = (project logs ⟨a,i⟩).index) (key : e.operation.acquires = some k) :
      Advance logs index canBlock clock s todo
        {s with waiting := State.modify s.waiting a (some k)} todo
  | run (allowed : s.waiting a = none ∨ ∃ k, s.waiting a = some k ∧ Op.acquires op = some k)
      (protocol : Op.protocol a op) (time : ∀ t, Op.sampled op = some t → t = clock a)
      (atIndex : index a i) (step : Step a i (canBlock a) s.cluster op next out flag)
      (front : todo a = projected logs a i op out s.cluster next flag :: rest) :
      Advance logs index canBlock clock s todo
        ⟨next,State.modify s.waiting a none⟩ (fun b => if b = a then rest else todo b)

variable {logs : Nat → List MemoryEntry} {index : Nat → Nat → Prop}
  {canBlock : Nat → Bool} {clock : Nat → Int} {s t : Scheduled} {todo more : Remaining}
  {e : Entry} {a i n : Nat}

theorem Advance.tick (go : Advance logs index canBlock clock s todo t more) :
    Tick canBlock clock s t := by
  cases go with
  | idle => exact .idle
  | contention free request busy => exact .contention free request busy
  | run allowed protocol time _ step => exact .run allowed protocol time step

theorem Advance.queue (go : Advance logs index canBlock clock s todo t more) (b : Nat) :
    todo b = more b ∨ ∃ e, todo b = e :: more b := by
  cases go with
  | idle | contention => exact .inl rfl
  | @run a _ _ _ _ _ _ _ _ _ _ _ _ front =>
    by_cases eq : b = a
    · subst b; exact .inr ⟨_,by simp only; exact front⟩
    · exact .inl (by simp [eq])

/-- One precise transition behind the change to an agent's queue. -/
structure Action (logs : Nat → List MemoryEntry) (index : Nat → Nat → Prop)
    (canBlock : Nat → Bool) (clock : Nat → Int) (s t : Scheduled)
    (a : Nat) (e : Entry) : Prop where
  allowed : s.waiting a = none ∨ ∃ k, s.waiting a = some k ∧ e.operation.acquires = some k
  protocol : e.operation.protocol a
  time : ∀ u, e.operation.sampled = some u → u = clock a
  clear : t.waiting = State.modify s.waiting a none
  position : ∃ i, index a i ∧
    Step a i (canBlock a) s.cluster e.operation t.cluster e.answer e.emit ∧
    e.index = (project logs ⟨a,i⟩).index
  input : e.before = reindex logs s.cluster
  output : e.after = reindex logs t.cluster

theorem Advance.action (go : Advance logs index canBlock clock s todo t more)
    (took : todo a = e :: more a) : Action logs index canBlock clock s t a e := by
  cases go with
  | idle | contention => exact False.elim (by have := congrArg List.length took; simp at this)
  | @run b _ _ _ _ _ _ _ allowed protocol time atIndex step front =>
    by_cases same : a = b
    · subst b
      have id := (List.cons.inj (took.symm.trans front)).1
      subst e
      exact ⟨allowed,protocol,time,rfl,⟨_,atIndex,step,rfl⟩,rfl,rfl⟩
    · simp [same] at took

/-- A comparison to a schedule has to cover all agents, not just one
whose observed outcome happens to agree. The initial recordings use
the same program, start, finish, completion and dispatch as AgentRun.
A completed run may have outstanding jobs or waiting records. Its own
finite sequence of protocol commands must have finished. -/
structure Corresponds (joint : CompletedRuns wit platform runs) where
  pending : Nat → Remaining
  absent : ∀ a, runs a = none → pending 0 a = []
  recorded : ∀ a run, runs a = some run → run.start.waiters = {} ∧
    Recording.Runs @observe run.dispatch run.start run.program run.finish run.result (pending 0 a)
  step : ∀ n, Advance joint.logs (Positioned wit.history n) wit.schedule.canBlock
    (fun a => (wit.schedule.clock n a).val) (wit.schedule.state n) (pending n)
    (wit.schedule.state (n+1)) (pending (n+1))
  complete : ∀ a, ∃ n, pending n a = []

namespace Corresponds
variable {joint : CompletedRuns wit platform runs} (c : Corresponds joint)

def queue (a : Nat) : Queue := ⟨fun n => c.pending n a,fun n => (c.step n).queue a,c.complete a⟩

theorem action (call : (c.queue a).performs n e) :
    Action joint.logs (Positioned wit.history n) wit.schedule.canBlock
      (fun a => (wit.schedule.clock n a).val) (wit.schedule.state n)
      (wit.schedule.state (n+1)) a e :=
  (c.step n).action call

theorem coverage (hit : (c.pending 0 a)[i]? = some e) :
    ∃ n, (c.queue a).performs n e ∧ (c.queue a).ordinal n = i ∧
      ∀ m f, (c.queue a).performs m f → (c.queue a).ordinal m = i → m = n ∧ f = e :=
  Queue.occurrence (q := c.queue a) hit

theorem actual (call : (c.queue a).performs n e) :
    ∃ run, runs a = some run ∧ Invoked run.dispatch e ∧
      (c.pending 0 a)[(c.queue a).ordinal n]? = some e := by
  have hit : (c.pending 0 a)[(c.queue a).ordinal n]? = some e := call.entry
  cases live : runs a with
  | none => rw [c.absent a live] at hit; contradiction
  | some r => exact ⟨_,rfl,invoked (c.recorded _ _ live).2 e (List.mem_of_getElem? hit),hit⟩

end Corresponds
end Ecma262.Runtime.WaitCorrespondence
