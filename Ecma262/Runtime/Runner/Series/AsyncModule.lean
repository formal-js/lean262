module

public import Ecma262.Runtime.Runner.Series.ModulesProof

@[expose] public section

namespace Ecma262.Runtime.Runner.Series.AsyncModule
open ModuleEntry
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- A log entry alone cannot make a rejected or suspended module pass.
The trace contains the same print object from setup through observation. -/
inductive Trace (δ : Dispatch) (r : Realm) (libs : List SourceText)
    (name : JSString) (src : SourceText) (files : Deferred.Directory) :
    Heap → Outcome Async.Result → Prop where
  | syntaxError (bad : ModuleEntry.Trace δ r libs (some log) name src files final (.ok .syntaxError)) :
      Trace δ r libs name src files final (.ok .syntaxError)
  | pending (wait : ModuleEntry.Trace δ r libs (some log) name src files final (.ok .pending)) :
      Trace δ r libs name src files final (.ok .pending)
  | resolutionError (bad : ModuleEntry.Trace δ r libs (some log) name src files final (.ok (.resolutionError promise reason))) :
      Trace δ r libs name src files final (.ok .threw)
  | rejected (bad : ModuleEntry.Trace δ r libs (some log) name src files final (.ok (.rejected promise reason))) :
      Trace δ r libs name src files final (.ok .threw)
  | output (done : ModuleEntry.Trace δ r libs (some log) name src files h (.ok .fulfilled))
      (read : Runs δ h (Async.observe r log) final (.ok (first,second)))
      (balance : Deferred.Balanced final (Deferred.taken h)) :
      Trace δ r libs name src files final (.ok (.output first second))

theorem Trace.reached (iso : δ.host.isolatedWaiters = true)
    (path : Trace δ r libs name src files h out) : Waiters.Reached δ h := by
  cases path with
  | syntaxError bad | pending bad | resolutionError bad | rejected bad => exact bad.reached iso
  | output done read _ => exact Waiters.Trace.runtime iso read (done.reached iso)

def search (p : RealmLayout.Policies) (libs : List SourceText) (setup : Async.Setup p libs)
    (name : JSString) (src : SourceText) (files : Deferred.Directory) (fuel jobLimit timerLimit : Nat) :
    Search (Trace (dispatch (RealmLayout.realm p) (Deferred.host p.agentSignifier p.agentCanSuspend))
      (RealmLayout.realm p) libs name src files) := do
  let r := RealmLayout.realm p
  let host := Deferred.host p.agentSignifier p.agentCanSuspend
  let ⟨ready,.ok (some log),s,start⟩ ← setup | throw "harness did not complete normally"
  let answer ← searchFrom p libs (some log) ready s start name src files fuel jobLimit timerLimit
  match answer with
  | ⟨_,.ok .syntaxError,next,bad⟩ => return ⟨_,_,next,.syntaxError bad⟩
  | ⟨_,.ok (.resolutionError _ _),next,bad⟩ => return ⟨_,_,next,.resolutionError bad⟩
  | ⟨_,.ok (.rejected _ _),next,bad⟩ => return ⟨_,_,next,.rejected bad⟩
  | ⟨_,.ok .pending,next,wait⟩ => return ⟨_,_,next,.pending wait⟩
  | ⟨h,.ok .fulfilled,next,done⟩ =>
    let ⟨final,.ok (_,_),last,read⟩ ← evaluateWith (dispatch r host) (frames r host)
      fuel next h (Async.observe r log) | throw "cannot read print log"
    let ⟨balance⟩ ← Deferred.auditCounts final (Deferred.taken h)
    return ⟨_,_,last,.output done read balance⟩
  | _ => throw "unexpected module completion"

def run (p : RealmLayout.Policies) (libs : List SourceText) (setup : Async.Setup p libs)
    (name : JSString) (src : SourceText) (files : Deferred.Directory) (fuel jobLimit timerLimit : Nat) :=
  Waiters.checked (δ := dispatch (RealmLayout.realm p) (Deferred.host p.agentSignifier p.agentCanSuspend))
    (search p libs setup name src files fuel jobLimit timerLimit) (fun trace => trace.reached rfl)

theorem completed (ok : Async.classify (run p libs setup name src files fuel jobLimit timerLimit) =
    .completed) :
    let r := RealmLayout.realm p
    let δ := dispatch r (Deferred.host p.agentSignifier p.agentCanSuspend)
    ∃ log h final, EvaluatedGraph δ r libs (some log) name src files h ∧
      Runs δ h (Async.observe r log) final (.ok (.string Async.marker,.undefined)) ∧
      Rejections.settled final = true ∧
      Nonempty (Memory.ExecutionWitness (Waiters.execution p.agentSignifier final)) := by
  obtain ⟨_,quiet,trace,verified⟩ := Async.classified ok
  cases trace with
  | output done read _ => exact ⟨_,_,_,done.evaluatedGraph,read,quiet,⟨verified.witness⟩⟩

end Ecma262.Runtime.Runner.Series.AsyncModule
