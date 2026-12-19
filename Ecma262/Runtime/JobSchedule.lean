module

public import Ecma262.Runtime.PromiseJobs
public import Ecma262.Runtime.AtomicWait
public import Ecma262.Runtime.WeakProcessing
public import Ecma262.Memory.Agents

@[expose] public section

namespace Ecma262.Runtime.JobSchedule

abbrev Agent := Nat
abbrev Time := Memory.Waiters.Time

/-- floor(t × 2ⁿ), in half-ticks. The canonical binary expansion makes
all finite projections exact, even for host times that are not dyadic. -/
def scaled (t : Time) : Nat → Nat
  | 0 => t.halves
  | n + 1 => 2 * scaled t n + (if t.fraction.bitAt n then 1 else 0)

def AtMost (a b : Time) : Prop := ∀ n, scaled a n ≤ scaled b n

/-- At every precision, the floor of a sum differs from the sum of the
floors by at most one. Requiring this at *all* precisions expresses exact
addition of non-negative real durations, without a clock resolution. -/
def Elapsed (start finish duration : Time) : Prop :=
  ∀ n, scaled start n + scaled duration n ≤ scaled finish n ∧
    scaled finish n ≤ scaled start n + scaled duration n + 1

def ValidDelay (d : Number) : Prop :=
  d.isFinite = true ∧ d.lessThan .zero = some false

def AfterDelay (start finish : Time) (d : Number) : Prop :=
  ValidDelay d ∧ ∃ duration, Elapsed start finish duration ∧ duration.atLeast d

/-- Generic and timed closures have no parameters and return normally.
The other variants retain the concrete payloads used in the runtime. -/
inductive Job where
  | generic (realm : Realm) (action : Program Unit)
  | timeout (realm : Realm) (delay : Number) (action : Program Unit)
  | promise (job : ScheduledPromiseJob)
  | resolve (realm : Realm) (cap : PromiseCapability) (result : Memory.Waiters.Result)
  | waitTimeout (job : ScheduledWaitTimeout)
  | cleanup (registry : ObjectId)

def Job.realm : Job → Option Realm
  | .generic r _ | .timeout r .. | .resolve r .. => some r
  | .promise job => job.realm
  | .waitTimeout job => some job.realm
  | .cleanup _ => none

def Job.delay : Job → Option Number
  | .timeout _ d _ => some d
  | .waitTimeout job => some job.delay
  | _ => none

def Job.promiseEntry : Job → Option ScheduledPromiseJob
  | .promise job => some job
  | _ => none

def Job.timeoutEntry : Job → Option ScheduledWaitTimeout
  | .waitTimeout job => some job
  | _ => none

def Job.resolveEntry : Job → Option (PromiseCapability × Memory.Waiters.Result)
  | .resolve _ cap result => some (cap,result)
  | _ => none

def Job.cleanupEntry : Job → Option ObjectId
  | .cleanup registry => some registry
  | _ => none

structure Enqueue where
  issuer : Agent
  job : Job

def Enqueue.target (e : Enqueue) : Agent :=
  (e.job.realm.map Realm.agentSignifier).getD e.issuer

def hostEnqueueGenericJob (issuer : Agent) (action : Program Unit) (r : Realm) : Enqueue :=
  ⟨issuer,.generic r action⟩

def hostEnqueueTimeoutJob (issuer : Agent) (action : Program Unit) (r : Realm)
    (d : Number) (_ : ValidDelay d) : Enqueue :=
  ⟨issuer,.timeout r d action⟩

def hostEnqueuePromiseJob (issuer : Agent) (h : Heap) (job : PromiseJob) (r : Option Realm) :
    Enqueue :=
  ⟨issuer,.promise ⟨job,r,getActiveScriptOrModule h.contexts⟩⟩

def recordRealm (h : Heap) : ScriptOrModule → Option Realm
  | .script i => (h.scripts i).map (·.realm)
  | .module i => (h.modules i).map (·.realm)

/-- GetActiveScriptOrModule and the realm of the topmost context that
contributes that origin. The host may choose a different running realm. -/
def Active (h : Heap) (origin : Option ScriptOrModule) : Prop :=
  getActiveScriptOrModule h.contexts = origin ∧
  ∀ id, origin = some id → ∃ ctx, h.contexts.find? (·.origin.isSome) = some ctx ∧
    recordRealm h id = some ctx.realm

def Prepared (h : Heap) : Prop := h.contexts ≠ []

/-- Host actions are executed programs as well. In particular nothing in
the scheduler permits the host to invent the result of a job. -/
structure Environment where
  dispatch : Agent → Dispatch
  initial : Agent → Realm
  prepare : Agent → Job → Program Unit
  cleanup : Agent → Job → Program Unit

def Enqueue.admitted (e : Enqueue) (atIssue : Heap) : Prop :=
  (∀ d, e.job.delay = some d → ValidDelay d) ∧
  match e.job with
  | .promise job =>
    e.target = e.issuer ∧
    job.origin = getActiveScriptOrModule atIssue.contexts ∧
    match job.job with
    | .reaction reaction _ => job.realm.isSome = reaction.handler.isSome
    | .thenable .. => job.realm.isSome = true
  | .waitTimeout job =>
    e.target = e.issuer ∧ job.record.agent = e.issuer ∧
    job.record.capability.isSome = true ∧ job.record.timeoutTime.isSome = true
  | .resolve r .. => e.issuer ≠ r.agentSignifier
  | _ => True

/-- Select a particular pending occurrence. Only the Promise queue
requires removing its head. A foreign resolver is selected in its owner
agent and its realm is checked there, never by invoking it remotely. -/
inductive Select (δ : Dispatch) : Heap → Job → Heap → Prop where
  | generic : Select δ h (.generic r action) h
  | timeout : Select δ h (.timeout r d action) h
  | promise (head : h.promiseJobs = job :: rest) :
      Select δ h (.promise job) {h with promiseJobs := rest}
  | waitTimeout (chosen : h.waitTimeouts = left ++ job :: right) :
      Select δ h (.waitTimeout job) {h with waitTimeouts := left ++ right}
  | resolve (selected : Executes δ h (.waiter .dequeue) h' (.ok (cap,result)))
      (found : h'.objects cap.resolve = some cell) (home : cell.realm = some r)
      (realm : Runs δ h' (getFunctionRealm r cap.resolve) h' (.ok r)) :
      Select δ h (.resolve r cap result) h'
  | cleanup (pending : h.cleanupJobs[i]? = some registry) :
      Select δ h (.cleanup registry) {h with cleanupJobs := h.cleanupJobs.eraseIdx i}

def Job.ready (job : Job) (a : Agent) (h : Heap) : Prop :=
  (∀ r, job.realm = some r → r.agentSignifier = a) ∧
  (∀ ctx ∈ h.contexts, ctx.realm.agentSignifier = a) ∧
  match job with
  | .promise p => p.realm.isSome = true → Prepared h ∧ Active h p.origin
  | _ => True

/-- Null-realm Promise jobs have no handler. Forbid entry to ECMAScript
function code through the dispatch, including indirect calls made by a
resolving function. The same built-in methods and host are retained. -/
def entersFunction (cell : Cell) (m : Method α) : Bool :=
  match cell.flavor, m with
  | .function _, .call .. | .function _, .construct .. => true
  | _, _ => false

def withoutFunctionCode (δ : Dispatch) : Dispatch :=
  {δ with eval := fun _ _ _ => none, body := fun stack o cell m =>
    if entersFunction cell m then none else δ.body stack o cell m}

/-- A job handles its own errors. In particular, a throw is not turned
into a normal return by this relation. -/
inductive Invoke (δ : Dispatch) (initial : Realm) : Heap → Job → Heap → Prop where
  | generic (run : Runs δ h action h' (.ok ())) :
      Invoke δ initial h (.generic r action) h'
  | timeout (run : Runs δ h action h' (.ok ())) :
      Invoke δ initial h (.timeout r d action) h'
  | promise (run : Runs δ h
        (runPromiseJob ((h.contexts.head?.map ExecutionContext.realm).getD initial) job.job)
        h' (.ok result))
      (nullRealm : job.realm = none → Runs (withoutFunctionCode δ) h
        (runPromiseJob ((h.contexts.head?.map ExecutionContext.realm).getD initial) job.job)
        h' (.ok result)) :
      Invoke δ initial h (.promise job) h'
  | resolve (run : Runs δ h (AtomicWait.resolveInAgentJob δ.host.agentSignifier cap result)
        h' (.ok ())) :
      Invoke δ initial h (.resolve r cap result) h'
  | waitTimeout (run : Runs δ h (AtomicWait.timeoutJob job.key job.record) h' (.ok ())) :
      Invoke δ initial h (.waitTimeout job) h'
  | cleanup (run : Runs δ h (finalizationJob registry) h' (.ok ())) :
      Invoke δ initial h (.cleanup registry) h'

def Environment.localAgent (env : Environment) (a : Agent) : Prop :=
  (env.dispatch a).host.agentSignifier = a ∧ (env.initial a).agentSignifier = a

/-- The heaps at entry to and return from the closure are separate from
the outer admission and cleanup boundaries. -/
inductive RunJobAt (env : Environment) (a : Agent) :
    Heap → Job → Heap → Heap → Heap → Prop where
  | run (agent : env.localAgent a) (idle : h.contexts = []) (select : Select (env.dispatch a) h job selected)
      (prepare : Runs (env.dispatch a) selected (env.prepare a job) ready (.ok ()))
      (prepared : job.ready a ready)
      (invoke : Invoke (env.dispatch a) (env.initial a) ready job done)
      (cleanup : Runs (env.dispatch a) done (env.cleanup a job) h' (.ok ()))
      (empty : h'.contexts = []) : RunJobAt env a h job ready done h'

def RunJob (env : Environment) (a : Agent) (h : Heap) (job : Job) (h' : Heap) : Prop :=
  ∃ ready done, RunJobAt env a h job ready done h'

theorem RunJob.boundaries (run : RunJob env a h job h') :
    h.contexts = [] ∧ h'.contexts = [] := by
  obtain ⟨_,_,run⟩ := run
  cases run; exact ⟨by assumption,by assumption⟩

theorem RunJob.promiseHead (run : RunJob env a h (.promise p) h') :
    h.promiseJobs.head? = some p := by
  obtain ⟨_,_,run⟩ := run
  cases run with
  | run _ _ select =>
    cases select with
    | promise head => rw [head]; rfl


structure Delivery where
  ticket : Nat
  invoke : Nat
  returned : Nat
  finish : Nat

/-- A position identifies an occurrence, not the fields of a job. Entries
at distinct positions may refer to the very same abstract closure. The
order of positions is independent of clock resolution. -/
structure Trace where
  clock : Nat → Time
  heap : Nat → Agent → Heap
  issued : Nat → Option Enqueue
  begins : Nat → Option Delivery
  evaluatingCode : Nat → Agent → Prop

namespace Trace

def started (t : Trace) (n : Nat) (d : Delivery) (e : Enqueue) : Prop :=
  t.begins n = some d ∧ t.issued d.ticket = some e

def launchedBefore (t : Trace) (n ticket : Nat) : Bool :=
  (List.range n).any fun i => (t.begins i).any (·.ticket == ticket)

/-- Occurrences still pending immediately before position n, in order of
issuance. Different job kinds have different selection rules. -/
def pending (t : Trace) (n : Nat) (a : Agent) : List Job :=
  (List.range n).filterMap fun i => do
    let e ← t.issued i
    if e.target == a && !t.launchedBefore n i then some e.job else none

/-- The existing runtime queues are projections of the pending jobs. In
particular a callback cannot enqueue a Promise job and have it disappear
between two job invocations. The resolver queue belongs to the target. -/
def agrees (t : Trace) (n : Nat) (a : Agent) : Prop :=
  let h := t.heap n a
  let pending := t.pending n a
  h.promiseJobs = pending.filterMap Job.promiseEntry ∧
  h.waitTimeouts = pending.filterMap Job.timeoutEntry ∧
  h.cleanupJobs = pending.filterMap Job.cleanupEntry ∧
  h.waiters.jobs a = pending.filterMap Job.resolveEntry

def inside (t : Trace) (n : Nat) (a : Agent) : Prop :=
  ∃ start d e, t.started start d e ∧ e.target = a ∧ start < n ∧ n < d.finish

def delivers (t : Trace) (env : Environment) (n : Nat) (d : Delivery) (e : Enqueue) : Prop :=
  let a := e.target
  d.ticket < n ∧ n < d.invoke ∧ d.invoke < d.returned ∧ d.returned < d.finish ∧
  (∀ delay, e.job.delay = some delay → AfterDelay (t.clock d.ticket) (t.clock n) delay) ∧
  (∀ p, e.job = .promise p → p.realm = none →
    ∀ m, d.invoke ≤ m → m < d.returned → ¬t.evaluatingCode m a) ∧
  RunJobAt env a (t.heap n a) e.job (t.heap d.invoke a) (t.heap d.returned a)
    (t.heap d.finish a)

end Trace

/-- Conditions on a complete (possibly infinite) host schedule. No global
priority is imposed between Promise, timeout, cleanup and generic work.
The jobs of distinct agents may overlap. The cleanup occurrences here
are those actually scheduled by the host, after WeakProcessing's choice. -/
structure RunJobs (env : Environment) (t : Trace) : Prop where
  monotone : ∀ n, AtMost (t.clock n) (t.clock (n+1))
  valid : ∀ i e, t.issued i = some e →
    env.localAgent e.issuer ∧ env.localAgent e.target ∧
    e.admitted (t.heap i e.issuer)
  future : ∀ i e, t.issued i = some e → ∃ n d, t.begins n = some d ∧ d.ticket = i
  once : ∀ n m d f, t.begins n = some d → t.begins m = some f → d.ticket = f.ticket → n = m
  executes : ∀ n d, t.begins n = some d →
    ∃ e, t.issued d.ticket = some e ∧ t.delivers env n d e
  exclusive : ∀ n m d f e g, t.started n d e → t.started m f g →
    e.target = g.target → n < m → d.finish ≤ m
  fifo : ∀ n m d f e g, t.started n d e → t.started m f g →
    e.target = g.target →
    e.job.promiseEntry.isSome = true → g.job.promiseEntry.isSome = true →
    d.ticket < f.ticket → n < m
  queues : ∀ n a, ¬t.inside n a → t.agrees n a

namespace RunJobs
variable {t : Trace} {env : Environment} (schedule : RunJobs env t)
include schedule

theorem admittedLater (post : t.issued i = some e) :
    ∃ n d, t.started n d e ∧ d.ticket = i ∧ i < n ∧
      RunJob env e.target (t.heap n e.target) e.job
        (t.heap d.finish e.target) := by
  obtain ⟨n,d,start,rfl⟩ := schedule.future _ _ post
  obtain ⟨j,recorded,delivered⟩ := schedule.executes _ _ start
  cases Option.some.inj (recorded.symm.trans post)
  exact ⟨n,d,⟨start,post⟩,rfl,delivered.1,_,_,delivered.2.2.2.2.2.2⟩

theorem generic_in_owner (post : t.issued i = some (hostEnqueueGenericJob a action r)) :
    ∃ n d, t.begins n = some d ∧ d.ticket = i ∧ i < n ∧
      RunJob env r.agentSignifier (t.heap n r.agentSignifier) (.generic r action)
        (t.heap d.finish r.agentSignifier) := by
  obtain ⟨n,d,⟨start,_⟩,ticket,lt,run⟩ := schedule.admittedLater post
  exact ⟨n,d,start,ticket,lt,run⟩

theorem timeout_in_owner (post : t.issued i = some (hostEnqueueTimeoutJob a action r d hd)) :
    ∃ n delivery, t.begins n = some delivery ∧ delivery.ticket = i ∧ i < n ∧
      AfterDelay (t.clock i) (t.clock n) d ∧
      RunJob env r.agentSignifier (t.heap n r.agentSignifier) (.timeout r d action)
        (t.heap delivery.finish r.agentSignifier) := by
  obtain ⟨n,delivery,start,rfl⟩ := schedule.future _ _ post
  obtain ⟨e,entry,delivered⟩ := schedule.executes _ _ start
  cases Option.some.inj (entry.symm.trans post)
  exact ⟨n,delivery,start,rfl,delivered.1,delivered.2.2.2.2.1 d rfl,_,_,delivered.2.2.2.2.2.2⟩

theorem promise_origin
    (post : t.issued i = some (hostEnqueuePromiseJob a (t.heap i a) job (some r))) :
    ∃ n d, t.begins n = some d ∧ d.ticket = i ∧ i < n ∧
      Prepared (t.heap d.invoke r.agentSignifier) ∧
      Active (t.heap d.invoke r.agentSignifier) (getActiveScriptOrModule (t.heap i a).contexts) := by
  obtain ⟨n,d,start,rfl⟩ := schedule.future _ _ post
  obtain ⟨e,entry,delivered⟩ := schedule.executes _ _ start
  cases Option.some.inj (entry.symm.trans post)
  refine ⟨n,d,start,rfl,delivered.1,?_⟩
  cases delivered.2.2.2.2.2.2 with
  | run _ _ _ _ ready => exact ready.2.2 rfl

theorem promise_serial (first : t.started n d e) (second : t.started m f g)
    (same : e.target = g.target)
    (p : e.job.promiseEntry.isSome = true) (q : g.job.promiseEntry.isSome = true)
    (before : d.ticket < f.ticket) : d.finish ≤ m :=
  schedule.exclusive _ _ _ _ _ _ first second same
    (schedule.fifo _ _ _ _ _ _ first second same p q before)

theorem queuesAtStart (launch : t.started n d e) : t.agrees n e.target := by
  apply schedule.queues
  rintro ⟨i,f,g,start,same,before,after⟩
  exact Nat.not_lt_of_ge (schedule.exclusive _ _ _ _ _ _ start launch same before) after

end RunJobs

/-- Optional joint interpretation with a concrete cluster and its progress
obligations. A job can span suspensions of the agent's executing thread.
Its admission and its invocation must occur in an active, unblocked agent. -/
structure InWorld (env : Environment) (t : Trace) {w : Memory.World A C V}
    (s : Memory.Scheduling w) : Prop where
  jobs : RunJobs env t
  progress : Memory.ForwardProgress s
  heaps : ∀ n a, t.heap n (w.groups.signifier a) = (w.state n a).heap
  canBlock : ∀ n a, (env.dispatch (w.groups.signifier a)).host.agentCanSuspend =
    (w.state n a).canBlock
  issuer : ∀ n e, t.issued n = some e → ∃ a, w.groups.signifier a = e.issuer
  active : ∀ n d e, t.started n d e →
    ∃ a, w.groups.signifier a = e.target ∧ s.available n a ∧ s.evaluates d.invoke a
  language : ∀ n a, t.evaluatingCode n (w.groups.signifier a) → s.evaluates n a

end Ecma262.Runtime.JobSchedule
