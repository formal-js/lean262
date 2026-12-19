module

public import Ecma262.Runtime.ScheduleAudit.Series

@[expose] public section

namespace Ecma262.Runtime.ScheduleAudit
open JobSchedule

/-- The data available at the exact enqueue command. In particular a
script captured by a callback need not be active at the end of the job. -/
structure Emission where
  heap : Heap
  job : PromiseJob
  realm : Option Realm

def Emission.scheduled (e : Emission) : ScheduledPromiseJob :=
  ⟨e.job,e.realm,getActiveScriptOrModule e.heap.contexts⟩

def Emission.post (e : Emission) : Post := ⟨e.heap,.promise e.scheduled⟩

theorem Emission.command (δ : Dispatch) (e : Emission) :
    Executes δ e.heap (.enqueuePromise e.job e.realm)
      {e.heap with promiseJobs := e.heap.promiseJobs ++ [e.scheduled]} (.ok ()) :=
  .enqueuePromise

/-- Every observed enqueue sees precisely the queue resulting from its
predecessors, including jobs that were pending at entry. -/
inductive Journal : List ScheduledPromiseJob → List Emission → List ScheduledPromiseJob → Prop where
  | nil : Journal q [] q
  | cons (before : e.heap.promiseJobs = q)
      (rest : Journal (q ++ [e.scheduled]) es final) : Journal q (e :: es) final

theorem Journal.append (one : Journal q es q') (two : Journal q' more final) :
    Journal q (es ++ more) final := by
  induction one with
  | nil => exact two
  | cons eq _ ih => exact .cons eq (ih two)

theorem Journal.contents (journal : Journal q es q') : q' = q ++ es.map Emission.scheduled := by
  induction journal with
  | nil => simp
  | cons _ _ ih => simpa using ih

def Grows (before after : List ScheduledPromiseJob) :=
  ∃ es, Journal before es after

theorem Grows.refl (q : List ScheduledPromiseJob) : Grows q q := ⟨[],.nil⟩

theorem Grows.trans (ab : Grows a b) (bc : Grows b c) : Grows a c := by
  obtain ⟨_,one⟩ := ab
  obtain ⟨_,two⟩ := bc
  exact ⟨_,one.append two⟩

set_option maxHeartbeats 1800000 in
/-- Simultaneous induction visits nested calls, host hooks, loops,
generator yields and async suspensions. No normality premise is needed. -/
theorem journal {p : Program α} (run : Runs δ h p h' out) :
    Grows h.promiseJobs h'.promiseJobs := by
  induction run using Runs.rec
    (motive_2 := fun {_ _} a _ _ b _ _ => Grows a.promiseJobs b.promiseJobs)
    (motive_3 := fun {_} a _ b _ _ _ => Grows a.promiseJobs b.promiseJobs)
    (motive_4 := fun a _ _ _ b _ => Grows a.promiseJobs b.promiseJobs)
    (motive_5 := fun {_} a _ b _ _ => Grows a.promiseJobs b.promiseJobs)
  all_goals try first
    | exact .refl _
    | assumption
    | apply Grows.trans <;> assumption
  case saveGenerator => exact id
  case generatorPause point _ _ _ _ _ _ _ _ ih => cases point <;> exact ih
  case enqueuePromise h job realm => exact ⟨[⟨h,job,realm⟩],.cons rfl .nil⟩
  case growBuffer allowed ih => cases allowed <;> exact ih

theorem duringPromise (step : RunPromiseJob δ owner initial h job next) :
    ∃ remaining es, h.promiseJobs = job :: remaining ∧ Journal remaining es next.promiseJobs := by
  cases step with
  | run _ head _ body =>
    obtain ⟨es,recorded⟩ := journal body
    exact ⟨_,es,head,recorded⟩

end Ecma262.Runtime.ScheduleAudit
