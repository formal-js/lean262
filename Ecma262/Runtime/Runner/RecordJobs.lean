module

public import Ecma262.Runtime.ScheduleAudit
public import Ecma262.Runtime.Runner.Waiters.Admission

@[expose] public section

namespace Ecma262.Runtime.Runner.RecordJobs
open JobSchedule ScheduleAudit
open Waiters.Timers (admits admits_iff)
set_option maxHeartbeats 2000000

/-- At each selection, read the realm from the actual Script or Module
record. It can differ from both the handler realm and the initial realm. -/
def owner (initial : Realm) : Option ScriptOrModule → Program Realm
  | none => pure initial
  | some (.script i) => do return (← Program.issue (.readScript i)).realm
  | some (.module i) => do return (← Program.issue (.readModule i)).realm

def context (origin : Option ScriptOrModule) (r : Realm) : ExecutionContext :=
  {realm := r, origin}

def prepare (initial : Realm) : Job → Program Unit
  | .promise j => do
    let r ← owner initial j.origin
    Program.issue (.replaceContexts [context j.origin r])
  | job => Program.issue (.replaceContexts [{realm := job.realm.getD initial}])

def environment (δ : Dispatch) (initial : Realm) : JobSchedule.Environment where
  dispatch _ := δ
  initial _ := initial
  prepare _ := prepare initial
  cleanup _ _ := .issue (.replaceContexts [])

variable {δ : Dispatch} {initial home : Realm} {h f : Heap} {j : ScheduledPromiseJob}
    {origin : Option ScriptOrModule}

structure Home (δ : Dispatch) (initial : Realm) (h : Heap) (origin : Option ScriptOrModule) where
  realm : Realm
  reads : Runs δ h (owner initial origin) h (.ok realm)
  record : ∀ id, origin = some id → recordRealm h id = some realm

def lookup (δ : Dispatch) (initial : Realm) (h : Heap) :
    (origin : Option ScriptOrModule) → Option (Home δ initial h origin)
  | none => some ⟨initial,.done,by simp⟩
  | some (.script i) =>
    match found : h.scripts i with
    | none => none
    | some s => some ⟨s.realm,.step (.readScript found) .done,by
        intro id eq; cases eq; simp [recordRealm,found]⟩
  | some (.module i) =>
    match found : h.modules i with
    | none => none
    | some m => some ⟨m.realm,.step (.readModule found) .done,by
        intro id eq; cases eq; simp [recordRealm,found]⟩

def ready (h : Heap) (j : ScheduledPromiseJob) (r : Realm) : Heap :=
  {h with contexts := [context j.origin r]}

theorem prepared (selected : Home δ initial h j.origin)
    (same : selected.realm.agentSignifier = δ.host.agentSignifier)
    (target : Allowed δ.host.agentSignifier j) :
    Job.ready (.promise j) δ.host.agentSignifier (ready h j selected.realm) := by
  refine ⟨?_,?_,?_⟩
  · intro r found
    have eq := target.1
    unfold Enqueue.target at eq
    rw [found] at eq
    exact eq
  · intro c mem
    obtain rfl := List.mem_singleton.mp mem
    exact same
  · intro _
    refine ⟨by simp [Prepared,ready],by simp [getActiveScriptOrModule,ready,context],?_⟩
    intro id eq
    exact ⟨context j.origin selected.realm,by simp [ready,context,eq],selected.record id eq⟩

theorem delivered (agent : initial.agentSignifier = δ.host.agentSignifier)
    (idle : h.contexts = []) (head : h.promiseJobs = j :: remaining)
    (selected : Home δ initial {h with promiseJobs := remaining} j.origin)
    (same : selected.realm.agentSignifier = δ.host.agentSignifier)
    (target : Allowed δ.host.agentSignifier j)
    (body : Invoke δ initial (ready {h with promiseJobs := remaining} j selected.realm)
      (.promise j) f) :
    RunJobAt (environment δ initial) δ.host.agentSignifier h (.promise j)
      (ready {h with promiseJobs := remaining} j selected.realm) f {f with contexts := []} := by
  refine .run ⟨rfl,agent⟩ idle (.promise head) ?_ (prepared selected same target)
    body (.step .replaceContexts .done) rfl
  exact selected.reads.bind_normal (.step .replaceContexts .done)

/-- Delivery records include the actual contexts and the heap resulting
from each invocation. Repeated queue entries remain separate occurrences. -/
structure Event where
  before : Heap
  job : ScheduledPromiseJob
  start : Heap
  returned : Heap

def Event.after (e : Event) : Heap := {e.returned with contexts := []}

def Event.checked (δ : Dispatch) (initial : Realm) (e : Event) : Prop :=
  Allowed δ.host.agentSignifier e.job ∧
  RunJobAt (environment δ initial) δ.host.agentSignifier e.before (.promise e.job)
    e.start e.returned e.after

inductive History (δ : Dispatch) (initial : Realm) :
    Heap → List Event → Heap → Prop where
  | done {h : Heap} (idle : h.contexts = []) (empty : h.promiseJobs = []) : History δ initial h [] h
  | next {f : Heap} {e : Event} (checked : Event.checked δ initial e) (head : e.before.promiseJobs = e.job :: rest)
      (posts : Grows rest e.after.promiseJobs)
      (later : History δ initial e.after es f) :
      History δ initial e.before (e :: es) f

structure Result (δ : Dispatch) (initial : Realm) (h : Heap) where
  heap : Heap
  next : Supply
  events : List Event
  proof : History δ initial h events heap

def drain (δ : Dispatch) (frames : Frames δ) (initial : Realm) (fuel : Nat) :
    Nat → Supply → (h : Heap) → Except String (Result δ initial h)
  | limit, s, h => do
    if idle : h.contexts.isEmpty then
      match oldest : h.promiseJobs with
      | [] => return ⟨h,s,[],.done (List.isEmpty_iff.mp idle) oldest⟩
      | job::queue =>
        match limit with
        | 0 => throw "job search exhausted"
        | n+1 =>
          if agent : initial.agentSignifier = δ.host.agentSignifier then
            if ok : admits δ.host.agentSignifier job then
              let selected := {h with promiseJobs := queue}
              let some picked := lookup δ initial selected job.origin |
                throw "missing Script or Module record for Promise job"
              if same : picked.realm.agentSignifier = δ.host.agentSignifier then
                let start := ready selected job picked.realm
                let ⟨mid,out,ns,proof⟩ ← checkJob δ frames fuel s start
                  (runPromiseJob picked.realm job.job) job.realm
                match out,proof with
                | .error _,_ => throw "promise job completed abruptly"
                | .ok result,run =>
                  let event : Event := ⟨h,job,start,mid⟩
                  let tail ← drain δ frames initial fuel n ns event.after
                  have allowed := admits_iff.mp ok
                  have invoked : Invoke δ initial start (.promise job) mid :=
                    .promise (result := result) run.1 run.2
                  have step := delivered agent (List.isEmpty_iff.mp idle) oldest picked
                    same allowed invoked
                  return ⟨tail.heap,tail.next,event::tail.events,
                    .next (e := event) ⟨allowed,step⟩ oldest (by simpa only [event,Event.after,start,ready,selected] using journal run.1) tail.proof⟩
              else throw "origin belongs to another agent"
            else throw "invalid handler realm or target agent"
          else throw "initial realm belongs to another agent"
    else throw "cannot start a job while a context is active"

theorem History.complete {events : List Event} (history : History δ initial h events f) :
    f.contexts = [] ∧ f.promiseJobs = [] ∧
    (∀ e ∈ events, Event.checked δ initial e) ∧
    ∃ log : List Emission, events.map Event.job = h.promiseJobs ++ log.map Emission.scheduled := by
  induction history with
  | done idle empty => exact ⟨idle,empty,by simp,[],by simp [empty]⟩
  | next checked head posts _ ih =>
    obtain ⟨idle,empty,all,log,issued⟩ := ih
    obtain ⟨extra,trace⟩ := posts
    refine ⟨idle,empty,?_,extra ++ log,?_⟩
    · exact List.forall_mem_cons.mpr ⟨checked,all⟩
    · simp [head,issued,trace.contents]

variable {es : List Event}

theorem History.allowed (history : History δ initial h es f) :
    ∀ j ∈ h.promiseJobs, Allowed δ.host.agentSignifier j := by
  obtain ⟨_,_,checked,log,eq⟩ := history.complete
  intro job mem
  have present : job ∈ es.map Event.job := by rw [eq]; exact List.mem_append_left _ mem
  obtain ⟨e,found,rfl⟩ := List.mem_map.mp present
  exact (checked e found).1

inductive Layout : List Event → List Row → Prop where
  | nil : Layout [] []
  | cons {e : Event} {posts : List Emission} {later : List Event} {rows : List Row}
      (journal : Journal e.before.promiseJobs.tail posts e.after.promiseJobs)
      (tail : Layout later rows) :
      Layout (e :: later) (block e.before e.start e.returned (.promise e.job)
        (posts.map Emission.post) ++ rows)

theorem History.series (history : History δ initial h es f)
    (quiet : ∀ e ∈ es, Quiet e.before δ.host.agentSignifier)
    (ended : Quiet f δ.host.agentSignifier) :
    ∃ rows, Series (environment δ initial) δ.host.agentSignifier h (h.promiseJobs.map Job.promise)
      f rows ∧ Layout es rows := by
  induction history with
  | done _ empty =>
    have queues := quiet_queues ended
    rw [empty] at queues ⊢
    exact ⟨[],.nil queues,.nil⟩
  | @next q _ _ e checked head growth later ih =>
    obtain ⟨rows,series,layout⟩ := ih (fun x mem => quiet _ (.tail _ mem)) ended
    obtain ⟨posts,log⟩ := growth
    have queues := quiet_queues (quiet e (.head _))
    rw [head,List.map_cons] at queues ⊢
    refine ⟨_,.cons (rows := rows) queues checked.2
      (admissible_journal log later.allowed) ?_,.cons ?_ layout⟩
    · rw [log.contents,List.map_append,List.map_map] at series
      rw [List.map_map]
      exact series
    · rw [head,List.tail_cons]
      exact log

def entry (initial : Realm) (h : Heap) := {h with contexts := [{realm := initial}]}

def first (initial : Realm) (h : Heap) (p : Program α) : Post :=
  ⟨h,.generic initial (initialJob p)⟩

theorem launch (localAgent : initial.agentSignifier = δ.host.agentSignifier)
    (idle : h.contexts = []) (run : Runs δ (entry initial h) p returned out)
    (rested : returned.contexts = []) :
    RunJobAt (environment δ initial) δ.host.agentSignifier h (first initial h p).job
      (entry initial h) returned returned := by
  refine .run ⟨rfl,localAgent⟩ idle .generic (.step .replaceContexts .done)
    ⟨?_,?_,trivial⟩ (.generic (run.capture.bind_normal .done)) ?_ rested
  · intro r eq; cases eq; exact localAgent
  · intro c mem; obtain rfl := List.mem_singleton.mp mem; exact localAgent
  · have eq : {returned with contexts := []} = returned := by rw [← rested]
    refine .step .replaceContexts ?_
    rw [eq]
    exact .done

/-- Every completed drain with only Promise jobs at the queue boundaries
gives a full schedule. No map of owners or per-job assumption about the
integrity of Script and Module records is required. -/
theorem schedule_drain (localAgent : initial.agentSignifier = δ.host.agentSignifier)
    (idle : h.contexts = []) (empty : Queues h δ.host.agentSignifier [])
    (run : Runs δ (entry initial h) p returned out)
    (history : History δ initial returned es f)
    (quiet : ∀ e ∈ es, Quiet e.before δ.host.agentSignifier)
    (ended : Quiet f δ.host.agentSignifier) :
    ∃ posts rows, Journal [] posts returned.promiseJobs ∧ Layout es rows ∧
      ∀ activity, RunJobs (environment δ initial)
        ((arrange (first initial h p) (block h (entry initial h) returned (first initial h p).job
          (posts.map Emission.post) ++ rows) f).trace δ.host.agentSignifier activity) := by
  obtain ⟨posts,log⟩ := journal run
  have start : (entry initial h).promiseJobs = [] := empty.1
  rw [start] at log
  obtain ⟨rows,series,layout⟩ := history.series quiet ended
  have complete := log.contents
  rw [List.nil_append] at complete
  have rested : returned.contexts = [] := by
    cases history with
    | done idle _ => exact idle
    | next checked => cases checked.2; assumption
  have admitted : Admits δ.host.agentSignifier (first initial h p) := by
    refine ⟨?_,(fun _ eq => by cases eq),trivial⟩
    exact localAgent
  refine ⟨posts,rows,log,layout,fun activity =>
    schedule ⟨rfl,localAgent⟩ empty admitted
      (.cons (rows := rows) (q := []) empty (launch localAgent idle run rested)
        (admissible_journal log history.allowed) ?_) activity⟩
  rw [complete,List.map_map] at series
  rw [List.nil_append,List.map_map]
  exact series

/-- A non-null job always sees the captured origin. The realm of the
context contributing it agrees with the actual record at invocation. -/
theorem History.active (history : History δ initial h es f)
    {e : Event} (mem : e ∈ es) (present : e.job.realm.isSome = true) :
    Prepared e.start ∧ Active e.start e.job.origin := by
  obtain ⟨_,_,events,_⟩ := history.complete
  cases (events e mem).2 with
  | run _ _ _ _ ready => exact ready.2.2 present

end Ecma262.Runtime.Runner.RecordJobs
