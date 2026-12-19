module

public import Ecma262.Runtime.Runner.NullRealm

@[expose] public section

namespace Ecma262.Runtime.Runner

def jobContext (owner : ScriptOrModule → Realm) (initial : Realm) (job : ScheduledPromiseJob) :
    ExecutionContext :=
  {realm := (job.origin.map owner).getD initial,origin := job.origin}

theorem prepared (owner : ScriptOrModule → Realm) (initial : Realm) (job : ScheduledPromiseJob) :
    PreparedForJob owner job [jobContext owner initial job] := by
  intro _
  refine ⟨by simp,?_,?_⟩
  · simp [getActiveScriptOrModule,jobContext]
  · intro s found
    exact ⟨jobContext owner initial job,by simp [jobContext,found],by simp [jobContext,found]⟩

/-- A finite host choice which repeatedly selects the oldest Promise
job until no Promise jobs remain. Other host queues are left untouched. -/
inductive Drained (δ : Dispatch) (owner : ScriptOrModule → Realm) (initial : Realm) :
    Heap → List ScheduledPromiseJob → Heap → Prop where
  | done (idle : h.contexts = []) (emptyQueue : h.promiseJobs = []) :
      Drained δ owner initial h [] h
  | next (step : RunPromiseJob δ owner initial h job mid)
      (rest : Drained δ owner initial mid jobs final) :
      Drained δ owner initial h (job :: jobs) final

theorem Drained.ends {δ owner initial h jobs final} (trace : Drained δ owner initial h jobs final) :
    final.contexts = [] ∧ final.promiseJobs = [] := by
  induction trace with
  | done idle done => exact ⟨idle,done⟩
  | next _ _ ih => exact ih

structure Batch (δ : Dispatch) (owner : ScriptOrModule → Realm) (initial : Realm) (h : Heap) where
  heap : Heap
  jobs : List ScheduledPromiseJob
  next : Supply
  proof : Drained δ owner initial h jobs heap

def drain (δ : Dispatch) (frames : Frames δ) (owner : ScriptOrModule → Realm)
    (initial : Realm) (fuel : Nat) :
    Nat → Supply → (h : Heap) → Except String (Batch δ owner initial h)
  | count, s, h =>
    match idle : h.contexts with
    | _::_ => .error "cannot start a job while a context is active"
    | [] =>
      match oldest : h.promiseJobs with
      | [] => .ok ⟨h,[],s,.done idle oldest⟩
      | job::rest =>
        match count with
        | 0 => .error "job search exhausted"
        | n+1 => do
          let ctx := jobContext owner initial job
          let ⟨mid,out,ns,proof⟩ ← checkJob δ frames fuel s
            {h with contexts := [ctx],promiseJobs := rest} (runPromiseJob ctx.realm job.job) job.realm
          match out, proof with
          | .error _, _ => throw "promise job completed abruptly"
          | .ok _, ok =>
            let tail ← drain δ frames owner initial fuel n ns {mid with contexts := []}
            return ⟨_,job :: tail.jobs,tail.next,
              .next (.run idle oldest (prepared owner initial job) ok.1) tail.proof⟩

end Ecma262.Runtime.Runner
