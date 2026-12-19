module

public import Ecma262.Runtime.PromiseHandlers.Continue

@[expose] public section

namespace Ecma262.Runtime.PromiseHandlers
open PromiseAudit PromiseAudit.States RealmStages ReferenceRecords HostLayer

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {r caller : Realm} {h f : Heap} {opts : ScriptSyntax.Options}
    {fn o a : ObjectId} {v reason : Value} {cap : PromiseCapability}
    {i j k : Nat} {s : PromiseState} {side : Bool}

local notation "dispatch" => ecmaDispatch caller opts

def resumeJob (cap : PromiseCapability) (a : ObjectId) (failed : Bool) (x : Value) :=
  PromiseJob.reaction ⟨some cap,failed,if failed then none else some ⟨a,none⟩⟩ x

def destination (cap : PromiseCapability) (side : Bool) (v : Value) :=
  call (.object (if side then cap.reject else cap.resolve)) .undefined [v]

/-- The thunk throws the captured reason or returns the captured value.
All objects on the fulfillment branch go through resolve again, including
objects which have become thenable in the meantime. -/
theorem resume_fulfilled (code : Code r h a (.promiseClosure (.thunk v side)))
    (x : Value) (step : Runs dispatch h (destination cap side v) f (.ok resultValue)) :
    Runs dispatch h (runPromiseJob r (resumeJob cap a false x)) f (.ok (some resultValue)) := by
  have ran : Runs dispatch h
      (hostCallJobCallback r.browser ⟨a,none⟩ .undefined [x]) h (restore side v) :=
    (JobCallback.unchanged_call rfl (fun _ => rfl)).mpr ((restore_call code).mpr ⟨rfl,rfl⟩)
  cases side
  · exact Runs.bind_normal ran.capture (Runs.bind_normal step .done)
  · apply Runs.bind_normal ran.capture
    change Runs _ _ (Program.bind (destination cap true v) _) _ _
    exact Runs.bind_normal step .done

/-- The missing rejection handler forwards the cleanup's reason
independently of any captured reason and the thunk's current code. -/
theorem resume_rejected (step : Runs dispatch h (destination cap true reason) f (.ok resultValue)) :
    Runs dispatch h (runPromiseJob r (resumeJob cap a true reason)) f (.ok (some resultValue)) :=
  by
    change Runs _ _ (Program.bind (destination cap true reason) _) _ _
    exact Runs.bind_normal step .done

def failedSide (side failed : Bool) := if failed then true else side
def payload (v : Value) (failed : Bool) (x : Value) := if failed then x else v

theorem Waiting.execute_after {start : Heap} (waiting : Waiting r h f s o a v side k j)
    (keep : Extends f start) (failed : Bool) (x : Value)
    (simple : Direct (failedSide side failed) (payload v failed x)) :
    let dst := failedSide side failed
    let y := payload v failed x
    let last := delivered r start ⟨k+1⟩ ⟨j+1⟩ dst y
    Runs dispatch start (runPromiseJob r (resumeJob (capAt k) a failed x))
      last (.ok (some .undefined)) ∧ hasState last ⟨k+1⟩ (outcome dst y) ∧
      Spent last ⟨j+1⟩ ∧ last.promiseJobs = start.promiseJobs := by
  intro dst y last
  obtain ⟨done,spent,_,_,jobs,_⟩ := delivered_at r start ⟨k+1⟩ ⟨j+1⟩ dst y
  have sent : Runs dispatch start (destination (capAt k) dst y) last (.ok .undefined) := by
    have code : Code r f (if dst then (capAt k).reject else (capAt k).resolve)
        (.promiseClosure (.resolve ⟨j+1⟩ dst)) := by
      generalize dst = d
      cases d
      · exact waiting.pair.resolve
      · exact waiting.pair.reject
    exact send (keep.thenCode code) (keep.1 _ _ waiting.downstream) (keep.2 _ _ waiting.available) simple
  refine ⟨?_,⟨_,false,done,rfl⟩,spent,jobs⟩
  cases failed
  · exact resume_fulfilled (keep.thenCode waiting.restore) _ sent
  · exact resume_rejected sent

/-- The host may run this continuation only when it is the oldest
queued job. Here the active script is absent at enqueue time. -/
theorem Waiting.oldest (waiting : Waiting r h f s o a v side k j)
    (failed : Bool) (x : Value)
    (simple : Direct (failedSide side failed) (payload v failed x))
    (idle : f.contexts = []) (owner : ScriptOrModule → Realm)
    (queued : f.promiseJobs = [⟨resumeJob (capAt k) a failed x,if failed then none else some r,none⟩]) :
    let job : ScheduledPromiseJob := ⟨resumeJob (capAt k) a failed x,if failed then none else some r,none⟩
    ∃ last, RunPromiseJob dispatch owner r f job last ∧
      hasState last ⟨k+1⟩ (outcome (failedSide side failed) (payload v failed x)) ∧
      Spent last ⟨j+1⟩ ∧ last.promiseJobs = [] := by
  intro job
  let ctx : ExecutionContext := {realm := r}
  let start := {f with contexts := [ctx],promiseJobs := []}
  have prep : PreparedForJob owner job [ctx] := by
    intro _
    exact ⟨by simp,rfl,fun _ bad => by contradiction⟩
  have keep : Extends f start := ⟨fun _ _ found => found,fun _ _ found => found⟩
  obtain ⟨run,state,spent,jobs⟩ :=
    waiting.execute_after (caller := caller) (opts := opts) keep failed x simple
  exact ⟨_,.run idle queued prep run,state,spent,jobs⟩

end Ecma262.Runtime.PromiseHandlers
