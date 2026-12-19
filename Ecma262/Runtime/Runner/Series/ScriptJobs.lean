module

public import Ecma262.Runtime.Runner.Series.ModulesProof
public import Ecma262.Runtime.Runner.Deferred.Identity

@[expose] public section

namespace Ecma262.Runtime.Runner.Series.ScriptJobs
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- Synchronous test files may still enqueue Promise reactions and
request imports. No print function or async harness is installed. -/
inductive Trace (δ : Dispatch) (r : Realm) (libs : List SourceText) (src : SourceText)
    (files : Deferred.Directory) : Heap → Outcome (ParseResult Completion) → Prop where
  | syntaxError (start : ModuleEntry.Start δ r libs none ready)
      (bad : Runs δ ready (script r src) f (.ok (.error errors))) :
      Trace δ r libs src files f (.ok (.error errors))
  | thrown (start : ModuleEntry.Start δ r libs none ready)
      (bad : Runs δ ready (script r src) f (.ok (.ok (.throw e)))) :
      Trace δ r libs src files f (.ok (.ok (.throw e)))
  | finished (start : ModuleEntry.Start δ r libs none ready)
      (ran : Runs δ ready (script r src) after (.ok (.ok (.normal value))))
      (idle : Runs δ after (Program.issue (.replaceContexts [])) cleared (.ok ()))
      (jobs : Deferred.Audited δ r files [] cleared f cache 0 f) :
      Trace δ r libs src files f (.ok (.ok (.normal value)))

theorem Trace.reached (iso : δ.host.isolatedWaiters = true)
    (trace : Trace δ r libs src files h out) : Waiters.Reached δ h := by
  cases trace with
  | syntaxError start bad | thrown start bad =>
    exact Waiters.Trace.runtime iso bad (start.reached iso)
  | finished start ran idle jobs =>
    exact jobs.schedule.trace iso (Waiters.Trace.runtime iso idle (Waiters.Trace.runtime iso ran (start.reached iso)))

def search (p : RealmLayout.Policies) (libs : List SourceText) (setup : ModuleEntry.Setup p libs)
    (src : SourceText) (files : Deferred.Directory) (fuel jobLimit timerLimit : Nat) :
    Search (Trace (dispatch (RealmLayout.realm p) (Deferred.host p.agentSignifier p.agentCanSuspend))
      (RealmLayout.realm p) libs src files) := do
  let r := RealmLayout.realm p
  let host := Deferred.host p.agentSignifier p.agentCanSuspend
  let δ := dispatch r host
  let fs := frames r host
  let ⟨ready,.ok true,s,start⟩ ← setup | throw "harness did not complete normally"
  let answer ← evaluateWith δ fs fuel {s with utcStep := 1} ready (script r src)
  match answer with
  | ⟨_,.ok (.error _),next,bad⟩ => return ⟨_,_,next,.syntaxError start bad⟩
  | ⟨_,.ok (.ok (.throw _)),next,bad⟩ => return ⟨_,_,next,.thrown start bad⟩
  | ⟨after,.ok (.ok (.normal _)),next,ran⟩ =>
    let batch ← Deferred.service fs r files fuel jobLimit timerLimit jobLimit [] next {after with contexts := []}
    let ⟨audited⟩ ← batch.audit 0 batch.heap
    return ⟨_,_,batch.next,.finished start ran (.step .replaceContexts .done) audited⟩
  | _ => throw "unexpected Script completion"

def run (p : RealmLayout.Policies) (libs : List SourceText) (setup : ModuleEntry.Setup p libs)
    (src : SourceText) (files : Deferred.Directory) (fuel jobLimit timerLimit : Nat) :=
  Waiters.checked (δ := dispatch (RealmLayout.realm p) (Deferred.host p.agentSignifier p.agentCanSuspend))
    (search p libs setup src files fuel jobLimit timerLimit) (fun trace => trace.reached rfl)

def classify {rel : Heap → Outcome (ParseResult Completion) → Prop} : Search rel → Status
  | .error why => .failed why
  | .ok ⟨_,.ok (.error _),_,_⟩ => .syntaxError
  | .ok ⟨h,.ok (.ok (.normal _)),_,_⟩ => if Rejections.settled h then .normal else .pending
  | .ok ⟨_,.ok (.ok (.throw _)),_,_⟩ => .threw
  | _ => .unexpected

theorem classified {rel : Heap → Outcome (ParseResult Completion) → Prop} {s : Search rel}
    (ok : classify s = .normal) :
    ∃ f value, Rejections.settled f = true ∧ rel f (.ok (.ok (.normal value))) := by
  unfold classify at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact ⟨_,_,by assumption,by assumption⟩

theorem completed (ok : classify (run p libs setup src files fuel jobLimit timerLimit) = .normal) :
    let r := RealmLayout.realm p
    let δ := dispatch r (Deferred.host p.agentSignifier p.agentCanSuspend)
    ∃ initial ready value after cleared final cache responses,
      Runs δ empty (initializeHostDefinedRealm r) initial (.ok ()) ∧
      EvaluatedList δ r initial libs ready ∧ Evaluated δ r ready src after (.normal value) ∧
      Runs δ after (Program.issue (.replaceContexts [])) cleared (.ok ()) ∧
      Deferred.Log δ r files [] cleared final cache responses ∧
      Deferred.Retained responses cache ∧ Deferred.Sourced δ r files cache ∧
      final.contexts = [] ∧ Rejections.Balanced [] final.rejectionEvents ∧
      synchronous {final with rejectionEvents := []} = true ∧
      Nonempty (Memory.ExecutionWitness (Waiters.execution p.agentSignifier final)) := by
  obtain ⟨_,_,quiet,trace,verified⟩ := classified ok
  cases trace with
  | finished start ran idle jobs =>
    obtain ⟨_,init,harness⟩ := start.harness
    obtain ⟨_,log⟩ := Deferred.recorded.mp jobs.schedule.history
    obtain ⟨drained,balanced⟩ := Rejections.settled_iff.mp quiet
    exact ⟨_,_,_,_,_,_,_,_,init,harness,evaluated_iff.mp ran,idle,log,log.retained.1,
      log.retained.2.1,jobs.schedule.ends.1,balanced,drained,⟨verified.witness⟩⟩

end Ecma262.Runtime.Runner.Series.ScriptJobs
