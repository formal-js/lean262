import Ecma262.Runtime.ScheduleAudit

namespace Checks.ScheduleAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.JobSchedule Ecma262.Runtime.ScheduleAudit

set_option maxHeartbeats 800000
set_option maxRecDepth 2048

variable (r : Realm)

def home : Realm := {r with browser := false}
def fn : ObjectId := ⟨401⟩
def first : PromiseReaction := ⟨none,false,some ⟨fn,none⟩⟩
def again : PromiseReaction := ⟨none,false,none⟩
def inner : ScheduledPromiseJob := ⟨.reaction again .null,none,none⟩
def outer : ScheduledPromiseJob := ⟨.reaction first .null,some (home r),none⟩

/-- A host callback with two equal posts. Both go to the back of
the same Promise queue. -/
def callback : Program Value := do
  triggerPromiseReactions (home r) [again,again] .null
  return .undefined

def host : LocalHost where
  initial := home r
  owner _ := home r
  dispatch := {
    host := {agentSignifier := r.agentSignifier}
    body := fun _ o _ m => match m with
      | .call .. => if o = fn then some (callback r) else none
      | _ => none}
  localAgent := rfl

def cell : Cell :=
  {base := Ordinary.create none,callable := true,flavor := .hostExotic,realm := some (home r)}

def base : Heap := Runner.empty.set fn (cell r)

def queued (ps : List ScheduledPromiseJob) := {base r with promiseJobs := ps}

def active (ps : List ScheduledPromiseJob) :=
  {queued r ps with contexts := [{realm := home r}]}

def a : Entry := ⟨queued r [outer r],outer r,none,active r [inner,inner]⟩
def b : Entry := ⟨queued r [inner,inner],inner,none,active r [inner]⟩
def c : Entry := ⟨queued r [inner],inner,none,active r []⟩

theorem issued :
    Runs (host r).dispatch (base r) (enqueueReaction (home r) first .null)
      (queued r [outer r]) (.ok ()) :=
  .loop (.stop (.step (.read (c := cell r) rfl) .done)) (.step .enqueuePromise .done)

theorem called : (a r).exec (host r).dispatch (host r).owner (home r) := by
  exact .step (.read (c := cell r) rfl)
    (.step (.invoke (c := cell r) (body := callback r) rfl rfl
      (.step .enqueuePromise (.step .enqueuePromise .done))) .done)

theorem history :
    Path (host r).dispatch (host r).owner (home r) (queued r [outer r]) [a r,b r,c r] (base r) :=
  .cons (e := a r) (q := []) rfl rfl (called r)
    (.cons (e := b r) (q := [inner]) rfl rfl .done
      (.cons (e := c r) (q := []) rfl rfl .done (.nil rfl rfl)))

theorem checked : ∀ e ∈ [a r,b r,c r], Compatible (host r) e := by
  intro e mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact ⟨⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,(fun _ _ eq => by cases eq)⟩,fun eq => by cases eq⟩
  · exact ⟨⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,(fun _ _ eq => by cases eq)⟩,fun _ => .done⟩
  · exact ⟨⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,(fun _ _ eq => by cases eq)⟩,fun _ => .done⟩

theorem nested :
    ∃ posts rows, Journal [] posts [outer r] ∧ Layout (host r) [a r,b r,c r] rows ∧
      ∀ activity, RunJobs ((host r).env [])
        ((seriesPlan (host r) (base r) (enqueueReaction (home r) first .null)
          (queued r [outer r]) (base r) posts rows).trace (host r).agent activity) :=
  schedule_path (host := host r) (issued r) (by intro x mem; cases mem) rfl
    ⟨rfl,rfl,rfl⟩ (history r) (checked r) ⟨rfl,rfl,rfl⟩

theorem exact_end :
    ∃ s : Plan, s.rows.length = 16 ∧ ∀ activity, RunJobs ((host r).env [])
      (s.trace (host r).agent activity) ∧
      (s.trace (host r).agent activity).heap 16 (host r).agent = base r := by
  obtain ⟨posts,rows,events,layout,schedule⟩ := nested r
  let s := seriesPlan (host r) (base r) (enqueueReaction (home r) first .null)
    (queued r [outer r]) (base r) posts rows
  have len : s.rows.length = 16 := series_length (history r) events layout
  exact ⟨s,len,fun activity => ⟨schedule activity,(s.stopped _ _ _ (Nat.le_of_eq len)).1⟩⟩

def timer (d : Number) : Post := ⟨base r,.timeout (home r) d (.done ())⟩

theorem timeout (d : Number) (ok : ValidDelay d) (activity : Nat → Prop) :
    RunJobs ((host r).env [])
      ((arrange (timer r d) (block (base r) (base r) (base r) (timer r d).job [])
        (base r)).trace (host r).agent activity) := by
  refine schedule (h := base r) ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,?_,trivial⟩ ?_ activity
  · intro x eq; cases eq; exact ok
  · exact .cons (posts := []) (ready := base r) (done := base r) (next := base r)
      (q := []) (rows := []) ⟨rfl,rfl,rfl,rfl⟩
      (.run ⟨rfl,rfl⟩ rfl .timeout (.step .replaceContexts .done)
        ⟨(fun _ eq => by cases eq; rfl),(fun _ mem => by cases mem),trivial⟩
        (.timeout .done) (.step .replaceContexts .done) rfl)
      (fun _ mem => by cases mem) (.nil ⟨rfl,rfl,rfl,rfl⟩)

theorem ordinary_resolver_incompatible {entry : Entry} {cap : PromiseCapability}
    (job : entry.job = forwarding cap arg origin)
    (found : entry.before.objects cap.resolve = some fnCell)
    (ordinary : fnCell.flavor = .function slots)
    (executed : entry.exec (host r).dispatch (host r).owner (host r).initial) :
    ¬ Compatible (host r) entry := by
  intro compat
  have invocation : Invoke (host r).dispatch (host r).initial
      (entry.ready (host r).owner (host r).initial) (.promise entry.job) entry.done :=
    .promise (result := entry.result) executed compat.restricted
  rw [job] at invocation
  exact user_resolver (h := entry.ready (host r).owner (host r).initial) found ordinary invocation

/-- A successful finite drain cannot begin by entering an ordinary user
function as the resolver of a handlerless fulfillment reaction. This
does not depend on fuel, the host or any schedule construction premises. -/
theorem cannot_drain_forwarding {δ : Dispatch} {h : Heap} {cap : PromiseCapability}
    {frames : Runner.Frames δ} {owner : ScriptOrModule → Realm} {initial : Realm}
    {batch : Runner.Batch δ owner initial h}
    (head : h.promiseJobs = forwarding cap arg origin :: rest)
    (found : h.objects cap.resolve = some fnCell) (ordinary : fnCell.flavor = .function slots) :
    Runner.drain δ frames owner initial fuel count supply h ≠ .ok batch := by
  intro ok
  obtain ⟨entries,path,_,restricted⟩ := certified_path ok
  generalize batch.heap = last at path
  cases path with
  | nil _ empty => rw [empty] at head; cases head
  | @cons q es e final idle front run tail =>
    have job := (List.cons.inj (front.symm.trans head)).1
    have invocation : Invoke δ initial (e.ready owner initial) (.promise e.job) e.done :=
      .promise (result := e.result) run (restricted e List.mem_cons_self)
    rw [job] at invocation
    exact user_resolver (h := e.ready owner initial) found ordinary invocation

theorem empty_handler_delivery (s : Runner.Supply) :
    ∃ batch, Runner.drain (host r).dispatch (Runner.noFrames _) (host r).owner
      (home r) 2 1 s (queued r [inner]) = .ok batch ∧ batch.heap = base r ∧
        batch.jobs = [inner] := by
  exact ⟨_,rfl,rfl,rfl⟩

end Checks.ScheduleAudit
