import Ecma262.Runtime.JobSchedule

namespace Checks.JobSchedule
open Ecma262 Ecma262.Runtime Ecma262.Runtime.JobSchedule
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2200

variable (r : Realm) {env : JobSchedule.Environment} {t : Trace} {h h' : Heap}

def home (a : Agent) := {r with agentSignifier := a}
def host : JobSchedule.Environment where
  dispatch a := {objectDispatch (home r a) with host := {agentSignifier := a}}
  initial a := home r a
  prepare a _ := .issue (.replaceContexts [{realm := home r a}])
  cleanup _ _ := .issue (.replaceContexts [])

def empty : Heap := {objects := fun _ => none,envs := fun _ => none}

def action : Program Unit := do
  if (← Program.issue .agentSignifier) ≠ 1 then return ← .raise .typeError

def remote := hostEnqueueGenericJob 0 action (home r 1)

def delivery : Delivery := ⟨0,2,3,4⟩

def exampleTrace : Trace where
  issued i := if i = 0 then some (remote r) else none
  begins i := if i = 1 then some delivery else none
  clock _ := .zero
  heap n a := {empty with contexts :=
    if a = 1 ∧ (n = 2 ∨ n = 3) then [{realm := home r 1}] else []}
  evaluatingCode _ _ := False

theorem remote_run :
    (exampleTrace r).delivers (host r) 1 delivery (remote r) := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_⟩
  · intro _ eq; cases eq
  · intro _ eq; cases eq
  · refine .run ⟨rfl,rfl⟩ rfl .generic (.step .replaceContexts .done) ?_
      (.generic (.step .agentSignifier .done)) (.step .replaceContexts .done) rfl
    refine ⟨?_,?_,trivial⟩
    · intro realm eq
      cases eq
      rfl
    · change ∀ ctx ∈ [({realm := home r 1} : ExecutionContext)], ctx.realm.agentSignifier = 1
      intro ctx mem
      obtain rfl := List.mem_singleton.mp mem
      rfl

theorem remote_queue (n a : Nat) (f : Job → Option α) (no : f (remote r).job = none) :
    ((exampleTrace r).pending n a).filterMap f = [] := by
  rw [Trace.pending,List.filterMap_filterMap,List.filterMap_eq_nil_iff]
  intro i _
  by_cases eq : i = 0
  · subst i
    change (if ((remote r).target == a && !(exampleTrace r).launchedBefore n 0) = true
      then some (remote r).job else none).bind f = none
    split <;> first | exact no | rfl
  · simp [exampleTrace,eq]

/-- A complete host execution. Agent 0 posts the job, which reads the
surrounding signifier in agent 1. The host prepares and clears the stack. -/
theorem remote_schedule : RunJobs (host r) (exampleTrace r) := by
  have issued {i e} (post : (exampleTrace r).issued i = some e) :
      i = 0 ∧ remote r = e := by simpa [exampleTrace] using post
  have begins {i d} (post : (exampleTrace r).begins i = some d) :
      i = 1 ∧ delivery = d := by simpa [exampleTrace] using post
  constructor
  · exact fun _ _ => Nat.le_refl _
  · intro i e post
    obtain ⟨rfl,rfl⟩ := issued post
    refine ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,?_,trivial⟩
    intro _ eq
    cases eq
  · intro i e post
    obtain ⟨rfl,rfl⟩ := issued post
    exact ⟨1,delivery,rfl,rfl⟩
  · intro n m d f left right _
    exact (begins left).1.trans (begins right).1.symm
  · intro n d left
    obtain ⟨rfl,rfl⟩ := begins left
    exact ⟨remote r,rfl,remote_run r⟩
  · intro n m d f e g left right _ lt
    exact False.elim (Nat.ne_of_lt lt ((begins left.1).1.trans (begins right.1).1.symm))
  · intro n m d f e g left right _ _ _ lt
    exact False.elim (Nat.ne_of_lt lt (congrArg Delivery.ticket
      ((begins left.1).2.symm.trans (begins right.1).2)))
  · intro n a _
    exact ⟨(remote_queue r n a Job.promiseEntry rfl).symm,
      (remote_queue r n a Job.timeoutEntry rfl).symm,
      (remote_queue r n a Job.cleanupEntry rfl).symm,
      (remote_queue r n a Job.resolveEntry rfl).symm⟩

theorem uncaught (e : Abrupt) :
    ¬RunJob env a h (.generic r (.fail e)) h' := by
  rintro ⟨_,_,run⟩
  cases run with
  | run _ _ _ _ _ invoke =>
    cases invoke with
    | generic body => cases body

theorem no_active_stack (busy : h.contexts ≠ []) : ¬RunJob env a h job h' :=
  fun run => busy run.boundaries.1

theorem repeated_promise_fifo (ok : RunJobs env t)
    (first : t.started n d ⟨a,.promise p⟩) (second : t.started m f ⟨a,.promise p⟩)
    (before : d.ticket < f.ticket) : d.finish ≤ m :=
  ok.promise_serial first second rfl rfl rfl before

theorem only_once (ok : RunJobs env t) (one : t.begins n = some d)
    (two : t.begins m = some f) (same : d.ticket = f.ticket) :
    n = m ∧ d = f := by
  obtain rfl := ok.once _ _ _ _ one two same
  exact ⟨rfl,Option.some.inj (one.symm.trans two)⟩

theorem exact_duration (duration : Time) : Elapsed .zero duration duration := by
  have zero (n : Nat) : scaled .zero n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [scaled,ih]; rfl
  intro n
  simp [zero]

theorem early_by_one_tick :
    ¬AfterDelay .zero (.ofTicks (Number.scale-1)) Number.one := by
  rintro ⟨_,duration,timing,minimum⟩
  have upper : 0 + duration.halves ≤ 2 * (Number.scale-1) := (timing 0).1
  change 2 * Number.ticks ⟨1023 * 2^52,by decide⟩ ≤ duration.halves at minimum
  rw [show Number.ticks ⟨1023 * 2^52,by decide⟩ = Number.scale by decide] at minimum
  have pos : Number.scale > 0 := by decide
  omega

theorem at_deadline :
    AfterDelay .zero (.ofMillis 1) Number.one :=
  ⟨by unfold ValidDelay; decide,_,exact_duration _,by
    change 2 * Number.ticks ⟨1023 * 2^52,by decide⟩ ≤ 2 * (1 * Number.scale)
    decide⟩

def barePromise : ScheduledPromiseJob :=
  ⟨.reaction ⟨none,false,none⟩ .null,none,none⟩

def prepared (a : Agent) (h : Heap) : Heap := {h with contexts := [{realm := home r a}]}

theorem null_promise (rest : List ScheduledPromiseJob) :
    let before := {empty with promiseJobs := barePromise :: rest}
    let after := {empty with promiseJobs := rest}
    RunJob (host r) 1 before (.promise barePromise) after ∧
    RunPromiseJob ((host r).dispatch 1) (fun _ => r) (home r 1) before barePromise after := by
  intro before after
  constructor
  · refine ⟨prepared r 1 after,prepared r 1 after, .run ⟨rfl,rfl⟩ rfl
      (.promise (rest := rest) rfl) (.step .replaceContexts .done) ?_
      (.promise (result := none) .done (fun _ => .done)) (.step .replaceContexts .done) rfl⟩
    refine ⟨(fun _ eq => by cases eq),?_,(fun eq => by cases eq)⟩
    intro ctx mem
    obtain rfl := List.mem_singleton.mp mem
    rfl
  · exact .run (h' := after) (stack := []) (rest := rest) (result := none)
      rfl rfl (fun eq => by cases eq) .done

theorem prepared_origin (p : ScheduledPromiseJob) (present : p.realm.isSome = true)
    (ok : Job.ready (.promise p) a h) :
    Prepared h ∧ Active h p.origin := ok.2.2 present

theorem wrong_script_rejected (p : ScheduledPromiseJob) (present : p.realm.isSome = true)
    (wrong : getActiveScriptOrModule h.contexts ≠ p.origin) : ¬Job.ready (.promise p) a h :=
  fun prepared => wrong (prepared_origin p present prepared).2.1

def loc : Memory.Waiters.Key := ⟨1,8⟩

def stale : ScheduledWaitTimeout :=
  ⟨home r 1,loc,⟨1,some ⟨⟨20⟩,⟨21⟩,⟨22⟩⟩,some .zero,.ok⟩,.zero⟩

def staleResult : Heap :=
  {empty with
    waiters := (empty.waiters.enterCriticalSection 1 0 loc).leaveCriticalSection 1 0 loc,
    memoryEvents := [⟨.synchronize,[]⟩]}

theorem stale_job :
    Runs ((host r).dispatch 1) (prepared r 1 empty) (AtomicWait.timeoutJob loc (stale r).record)
      (prepared r 1 staleResult) (.ok ()) := by
  refine .step (.waiter (.localStep trivial) (.enter rfl ⟨fun _ => by simp [prepared,empty,Memory.Waiters.State.owner,Memory.Waiters.State.owners],rfl⟩
    (fun _ mem => by cases mem))) ?_
  refine .step (.waiter (.localStep trivial) (.absent ⟨rfl,rfl⟩ (fun mem => by cases mem))) ?_
  exact .step (.waiter (.localStep trivial) (.leave ⟨rfl,rfl⟩ rfl (fun _ mem => by cases mem))) .done

/-- The waiter was notified first. Its timeout job is still delivered,
but finds no matching record and releases the section without resolving twice. -/
theorem stale_timeout :
    let before := {empty with waitTimeouts := [stale r]}
    RunJob (host r) 1 before (.waitTimeout (stale r)) staleResult ∧
    AtomicWait.RunTimeoutJob ((host r).dispatch 1) before (stale r) .zero staleResult := by
  intro before
  constructor
  · refine ⟨prepared r 1 empty,prepared r 1 staleResult,.run ⟨rfl,rfl⟩ rfl
      (.waitTimeout (left := []) (right := []) rfl) (.step .replaceContexts .done) ?_
      (.waitTimeout (stale_job r)) (.step .replaceContexts .done) rfl⟩
    refine ⟨?_,?_,trivial⟩
    · intro realm eq; cases eq; rfl
    · intro ctx mem
      obtain rfl := List.mem_singleton.mp mem
      rfl
  · exact .run (left := []) (right := []) (stack := []) (job := stale r) (elapsed := .zero)
      (h₁ := prepared r 1 staleResult) rfl rfl (Nat.le_refl 0) rfl (by simp) (stale_job r)

end Checks.JobSchedule
