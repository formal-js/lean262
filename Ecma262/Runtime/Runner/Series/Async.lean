module

public import Ecma262.Runtime.Runner.Series.Rejections
public import Ecma262.Runtime.Runner.Series.Source
public import Ecma262.Runtime.Runner.Deferred

@[expose] public section

namespace Ecma262.Runtime.Runner.Series.Async
open Waiters.Timers
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- Host communication uses a private null-prototype log. Only the
non-enumerable print closure is published to the Script. Capture String
before test code can replace it. All of this code runs in the ECMA realm. -/
def install : SourceText := .string (lit "(function(s){let out=Object.create(null),i=0;Object.defineProperty(globalThis,'print',{value:x=>{let m=s(x);out[i++]=m;},writable:true,configurable:true});return out;})(String);")

def bootstrap (r : Realm) (libs : List SourceText) : Program (Option ObjectId) := do
  let .ok (.normal (some (.object log))) ← script r install | return none
  if ← load r libs then return some log else return none

def prefixProgram (r : Realm) (libs : List SourceText) : Program (Option ObjectId) := do
  initializeHostDefinedRealm r
  bootstrap r libs

abbrev Setup (p : RealmLayout.Policies) (libs : List SourceText) :=
  Search (Runs (dispatch (RealmLayout.realm p) (Deferred.host p.agentSignifier p.agentCanSuspend)) empty
    (prefixProgram (RealmLayout.realm p) libs))

def prepare (p : RealmLayout.Policies) (libs : List SourceText) (budget fuel : Nat) :
    Setup p libs :=
  let r := RealmLayout.realm p
  let host := Deferred.host p.agentSignifier p.agentCanSuspend
  follow (withReader (startRealm r host fuel) (chartReader budget))
    fuel (fun _ => bootstrap r libs) (frames r host)

def observe (r : Realm) (log : ObjectId) : Program (Value × Value) := do
  Program.issue (.replaceContexts [{realm := r}])
  let first ← get log (key "0")
  let second ← get log (key "1")
  return (first,second)

inductive Result where
  | syntaxError | threw | pending | output (first second : Value)

inductive Trace (δ : Dispatch) (r : Realm) (libs : List SourceText) (text : SourceText)
    (files : Deferred.Directory) :
    Heap → Outcome Result → Prop where
  | rejected (start : Runs δ empty (prefixProgram r libs) ready (.ok (some log)))
      (bad : Runs δ ready (script r text) final (.ok (.error errors))) :
      Trace δ r libs text files final (.ok .syntaxError)
  | threw (start : Runs δ empty (prefixProgram r libs) ready (.ok (some log)))
      (thrown : Runs δ ready (script r text) final (.ok (.ok (.throw value)))) :
      Trace δ r libs text files final (.ok .threw)
  | finished (start : Runs δ empty (prefixProgram r libs) ready (.ok (some log)))
      (ran : Runs δ ready (script r text) after (.ok (.ok (.normal value))))
      (idle : Runs δ after (Program.issue (.replaceContexts [])) cleared (.ok ()))
      (jobs : Deferred.Audited δ r files [] cleared settled resultCache 0 final)
      (read : Runs δ settled (observe r log) final (.ok (first,second))) :
      Trace δ r libs text files final (.ok (.output first second))

theorem Trace.reached (iso : δ.host.isolatedWaiters = true)
    (tr : Trace δ r libs text files h out) : Waiters.Reached δ h := by
  cases tr with
  | rejected start bad | threw start bad =>
    exact Waiters.Trace.runtime iso bad (Waiters.Trace.runtime iso start .start)
  | finished start ran idle jobs read =>
    exact Waiters.Trace.runtime iso read (jobs.schedule.trace iso
      (Waiters.Trace.runtime iso idle
        (Waiters.Trace.runtime iso ran (Waiters.Trace.runtime iso start .start))))

def search (p : RealmLayout.Policies) (libs : List SourceText) (setup : Setup p libs)
    (text : SourceText) (files : Deferred.Directory) (fuel jobLimit timerLimit : Nat) :
    Search (Trace (dispatch (RealmLayout.realm p) (Deferred.host p.agentSignifier p.agentCanSuspend))
      (RealmLayout.realm p) libs text files) := do
  let r := RealmLayout.realm p
  let host := Deferred.host p.agentSignifier p.agentCanSuspend
  let δ := dispatch r host
  let fs := frames r host
  let ⟨ready,.ok (some log),s,start⟩ ← setup | throw "harness did not complete normally"
  -- One simulated millisecond per clock read lets busy-waiting
  -- Scripts make progress while retaining the host timer floor.
  let answer ← evaluateWith δ fs fuel {s with utcStep := 1} ready (script r text)
  match answer with
  | ⟨_,.ok (.error _),next,bad⟩ => return ⟨_,_,next,.rejected start bad⟩
  | ⟨_,.ok (.ok (.throw _)),next,bad⟩ => return ⟨_,_,next,.threw start bad⟩
  | ⟨after,.ok (.ok (.normal _)),next,ran⟩ =>
    let batch ← Deferred.service fs r files fuel jobLimit timerLimit jobLimit [] next {after with contexts := []}
    let ⟨final,.ok (_, _),last,read⟩ ← evaluateWith δ fs fuel batch.next batch.heap (observe r log)
      | throw "cannot read print log"
    let ⟨audited⟩ ← batch.audit 0 final
    return ⟨_,_,last,.finished start ran (.step .replaceContexts .done) audited read⟩
  | _ => throw "unexpected Script completion"

def run (p : RealmLayout.Policies) (libs : List SourceText) (setup : Setup p libs)
    (text : SourceText) (files : Deferred.Directory) (fuel jobLimit timerLimit : Nat) :=
  Waiters.checked (δ := dispatch (RealmLayout.realm p) (Deferred.host p.agentSignifier p.agentCanSuspend))
    (search p libs setup text files fuel jobLimit timerLimit) (fun trace => trace.reached rfl)

inductive Verdict where
  | completed | pending | threw | syntaxError | unexpected | missing | duplicate | failed (why : String)

def marker : JSString := lit "Test262:AsyncTestComplete"

def classify {rel : Heap → Outcome Result → Prop} (s : Search rel) : Verdict :=
  match s with
  | .error why => .failed why
  | .ok ⟨_,.ok .threw,_,_⟩ => .threw
  | .ok ⟨_,.ok .pending,_,_⟩ => .pending
  | .ok ⟨_,.ok .syntaxError,_,_⟩ => .syntaxError
  | .ok ⟨h,.ok (.output first second),_,_⟩ =>
    if first = .undefined then
      if h.dynamicRequests.isEmpty && h.loadRequests.isEmpty then .missing else .pending
    else if second = .undefined then
      if first = .string marker then
        if Rejections.settled h then .completed else .pending
      else .unexpected
    else .duplicate
  | _ => .unexpected

theorem classified {rel : Heap → Outcome Result → Prop} {s : Search rel}
    (ok : classify s = .completed) :
    ∃ f, Rejections.settled f = true ∧ rel f (.ok (.output (.string marker) .undefined)) := by
  unfold classify at ok
  split at ok <;> try contradiction
  split at ok
  · split at ok <;> contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  subst_vars
  exact ⟨_,by assumption,by assumption⟩

theorem installed (start : Runs δ empty (prefixProgram r libs) ready (.ok (some log))) :
    ∃ initial mid,
      Runs δ empty (initializeHostDefinedRealm r) initial (.ok ()) ∧
      Evaluated δ r initial install mid (.normal (some (.object log))) ∧
      EvaluatedList δ r mid libs ready := by
  obtain ⟨initial,_,init,rest⟩ := Series.split start
  obtain ⟨mid,result,setup,loadLibs⟩ := Series.split rest
  split at loadLibs <;> try solve | cases loadLibs
  obtain ⟨_,flag,loaded,done⟩ := Series.split loadLibs
  cases flag <;> cases done
  exact ⟨_,_,init,evaluated_iff.mp setup,list_iff.mp (load_iff.mp loaded)⟩

theorem completed (ok : classify (run p libs setup text files fuel jobLimit timerLimit) = .completed) :
    let r := RealmLayout.realm p
    let δ := dispatch r (Deferred.host p.agentSignifier p.agentCanSuspend)
    ∃ initial mid ready log after value cleared settled resultCache final,
      Runs δ empty (initializeHostDefinedRealm r) initial (.ok ()) ∧
      Evaluated δ r initial install mid (.normal (some (.object log))) ∧
      EvaluatedList δ r mid libs ready ∧
      Evaluated δ r ready text after (.normal value) ∧
      Runs δ after (Program.issue (.replaceContexts [])) cleared (.ok ()) ∧
      Deferred.Schedule δ r files [] cleared settled resultCache ∧ settled.contexts = [] ∧ settled.promiseJobs = [] ∧
      settled.waitTimeouts = [] ∧
      Runs δ settled (observe r log) final (.ok (.string marker,.undefined)) ∧
      Rejections.settled final = true ∧
      Nonempty (Memory.ExecutionWitness (Waiters.execution p.agentSignifier final)) := by
  obtain ⟨final,quiet,trace,verified⟩ := classified ok
  cases trace with
  | finished start test idle jobs read =>
    obtain ⟨_,_,init,installRun,libraries⟩ := installed start
    exact ⟨_,_,_,_,_,_,_,_,_,_,init,installRun,libraries,evaluated_iff.mp test,idle,jobs.schedule,
      jobs.schedule.ends.1,jobs.schedule.ends.2.1,jobs.schedule.ends.2.2.1,read,quiet,⟨verified.witness⟩⟩

end Ecma262.Runtime.Runner.Series.Async
