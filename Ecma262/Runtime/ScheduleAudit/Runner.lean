module

public import Ecma262.Runtime.ScheduleAudit.Journal
public import Ecma262.Runtime.Runner.Jobs

@[expose] public section

namespace Ecma262.Runtime.ScheduleAudit
open JobSchedule

variable {δ : Dispatch} {owner : ScriptOrModule → Realm} {initial : Realm}
    {h final : Heap} {jobs : List ScheduledPromiseJob}

/-- Independent of host admissibility, the entire drain history is its
input queue followed by the enqueue journal of each invocation in order. -/
theorem drained (ok : Runner.Drained δ owner initial h jobs final) :
    ∃ es : List Emission, jobs = h.promiseJobs ++ es.map Emission.scheduled := by
  induction ok with
  | done _ empty => exact ⟨[],by simp [empty]⟩
  | next step _ ih =>
    obtain ⟨q,es,head,log⟩ := duringPromise step
    obtain ⟨later,eq⟩ := ih
    exact ⟨es ++ later,by simp [eq,head,log.contents]⟩

structure Entry where
  before : Heap
  job : ScheduledPromiseJob
  result : Option Value
  done : Heap

def Entry.ready (entry : Entry) (owner : ScriptOrModule → Realm) (initial : Realm) : Heap :=
  {entry.before with
    contexts := [Runner.jobContext owner initial entry.job],
    promiseJobs := entry.before.promiseJobs.tail}

def Entry.action (entry : Entry) (owner : ScriptOrModule → Realm) (initial : Realm) :=
  runPromiseJob (Runner.jobContext owner initial entry.job).realm entry.job.job

def Entry.exec (entry : Entry) (δ : Dispatch) (owner : ScriptOrModule → Realm) (initial : Realm) :=
  Runs δ (entry.ready owner initial) (entry.action owner initial) entry.done (.ok entry.result)

def Entry.after (entry : Entry) : Heap := {entry.done with contexts := []}

/-- The runner always uses the canonical singleton stack. Retain the
actual heap at return, before cleanup erases that stack. -/
inductive Path (δ : Dispatch) (owner : ScriptOrModule → Realm) (initial : Realm) :
    Heap → List Entry → Heap → Prop where
  | nil {h : Heap} (idle : h.contexts = []) (empty : h.promiseJobs = []) : Path δ owner initial h [] h
  | cons {e : Entry} {final : Heap} (idle : e.before.contexts = []) (head : e.before.promiseJobs = e.job :: q)
      (run : e.exec δ owner initial) (tail : Path δ owner initial e.after es final) :
      Path δ owner initial e.before (e :: es) final

theorem Path.drained (ok : Path δ owner initial h es final) :
    Runner.Drained δ owner initial h (es.map Entry.job) final := by
  induction ok with
  | nil idle empty => exact .done idle empty
  | cons idle head run _ ih =>
    unfold Entry.exec Entry.ready at run
    rw [head,List.tail_cons] at run
    exact .next (.run idle head (Runner.prepared owner initial _) run) ih

set_option maxHeartbeats 800000 in
theorem certified_path {frames : Runner.Frames δ} {fuel count : Nat} {supply : Runner.Supply}
    {batch : Runner.Batch δ owner initial h}
    (ok : Runner.drain δ frames owner initial fuel count supply h = .ok batch) :
    ∃ entries, Path δ owner initial h entries batch.heap ∧ entries.map Entry.job = batch.jobs ∧
      ∀ e ∈ entries, e.job.realm = none →
        e.exec (withoutFunctionCode δ) owner initial := by
  induction count generalizing h supply with
  | zero =>
    rw [Runner.drain] at ok
    split at ok
    · cases ok
    · split at ok
      · cases ok; exact ⟨[],.nil (by assumption) (by assumption),rfl,by simp⟩
      · cases ok
  | succ count ih =>
    rw [Runner.drain] at ok
    split at ok
    · cases ok
    · rename_i idle
      split at ok
      · cases ok; exact ⟨[],.nil idle (by assumption),rfl,by simp⟩
      · rename_i job rest head
        dsimp only [Bind.bind,Except.bind] at ok
        split at ok
        · cases ok
        · rename_i answer evaluated
          rcases answer with ⟨done,result,next,proof⟩
          cases result with
          | error => cases ok
          | ok value =>
            dsimp only at ok
            split at ok
            · cases ok
            · rename_i tail returned
              cases ok
              obtain ⟨es,path,eq,restProof⟩ := ih returned
              let entry : Entry := ⟨h,job,value,done⟩
              refine ⟨entry :: es,.cons (e := entry) (q := rest) idle head ?_ path,?_,?_⟩
              · unfold Entry.exec Entry.ready
                simp only [entry,head,List.tail_cons]
                exact proof.1
              · simp [entry,eq]
              · intro e mem noRealm
                rcases List.mem_cons.mp mem with rfl|later
                · unfold Entry.exec Entry.ready
                  simp only [entry,head,List.tail_cons]
                  exact proof.2 noRealm
                · exact restProof e later noRealm

theorem path_of_drain {frames : Runner.Frames δ} {fuel count : Nat} {supply : Runner.Supply}
    {batch : Runner.Batch δ owner initial h}
    (ok : Runner.drain δ frames owner initial fuel count supply h = .ok batch) :
    ∃ entries, Path δ owner initial h entries batch.heap ∧ entries.map Entry.job = batch.jobs := by
  obtain ⟨entries,path,eq,_⟩ := certified_path ok
  exact ⟨entries,path,eq⟩

end Ecma262.Runtime.ScheduleAudit
