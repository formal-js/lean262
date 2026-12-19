module

public import Ecma262.Runtime.Runner.Deferred.Proof
public import Ecma262.Runtime.Runner.Series.Async

@[expose] public section

namespace Ecma262.Runtime.Runner.Series.ModuleEntry
open Deferred
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

abbrev Setup (p : RealmLayout.Policies) (libs : List SourceText) :=
  Search (Runs (dispatch (RealmLayout.realm p) (Deferred.host p.agentSignifier p.agentCanSuspend))
      empty (do initializeHostDefinedRealm (RealmLayout.realm p)
                load (RealmLayout.realm p) libs))

def prepare (p : RealmLayout.Policies) (libs : List SourceText) (budget fuel : Nat) :
    Setup p libs :=
  let r := RealmLayout.realm p
  let localHost := Deferred.host p.agentSignifier p.agentCanSuspend
  follow (withReader (startRealm r localHost fuel) (chartReader budget))
    fuel (fun _ => load r libs) (frames r localHost)

def directory (name : JSString) (src : SourceText) (files : Directory) : Directory :=
  {files with sources := (name,src) :: files.sources}

def graph (r : Realm) (m : ModuleId) : Program ObjectId := do
  let promise ← loadRequestedModules r m
  Program.issue (.replaceContexts [])
  return promise

/-- A pending promise is distinct from a rejection and from exhaustion
of the runner's search budget. -/
def poll (promise : ObjectId) : Program (Option Value) := do
  let some slots := (← read promise).promise | required none
  match slots.state with
  | .fulfilled value => return some value
  | .rejected reason => .fail (.thrown reason)
  | .pending .. => return none

def link (r : Realm) (m : ModuleId) (loaded : ObjectId) : Program Bool := do
  let some _ ← poll loaded | return false
  Program.issue (.replaceContexts [{realm := r}])
  linkModule m
  return true

def launch (r : Realm) (m : ModuleId) : Program ObjectId := do
  let promise ← evaluateModule r m
  Program.issue (.replaceContexts [])
  return promise

/-- The log is part of the initial derivation. A caller observing an
async module must read exactly the log returned during that setup. -/
def Start (δ : Dispatch) (r : Realm) (libs : List SourceText) (log : Option ObjectId)
    (ready : Heap) : Prop :=
  match log with
  | none => Runs δ empty (do initializeHostDefinedRealm r; load r libs) ready (.ok true)
  | some out => Runs δ empty (Async.prefixProgram r libs) ready (.ok (some out))

theorem Start.reached (iso : δ.host.isolatedWaiters = true)
    (path : Start δ r libs log ready) : Waiters.Reached δ ready := by
  cases log <;> exact Waiters.Trace.runtime iso path .start

inductive Loaded (δ : Dispatch) (r : Realm) (libs : List SourceText) (log : Option ObjectId)
    (name : JSString) (src : SourceText) (files : Directory) :
    ModuleId → ObjectId → Heap → Cache → Prop where
  | intro (start : Start δ r libs log ready)
      (parsed : Runs δ ready (parseSourceModule r src) stored (.ok (.ok m)))
      (requested : Runs δ stored (graph r m) busy (.ok promise))
      (jobs : Audited δ r (directory name src files) [((name,false),m)] busy h cache 0 h) :
      Loaded δ r libs log name src files m promise h cache

theorem Loaded.reached (iso : δ.host.isolatedWaiters = true)
    (path : Loaded δ r libs log name src files m promise h cache) : Waiters.Reached δ h := by
  cases path with
  | intro start parsed requested jobs =>
    exact jobs.schedule.trace iso (Waiters.Trace.runtime iso requested
      (Waiters.Trace.runtime iso parsed (start.reached iso)))

inductive Result where
  | syntaxError | pending | fulfilled
  | resolutionError (loaded : ObjectId) (reason : Abrupt)
  | rejected (promise : ObjectId) (reason : Abrupt)

inductive Trace (δ : Dispatch) (r : Realm) (libs : List SourceText) (log : Option ObjectId)
    (name : JSString) (src : SourceText) (files : Directory) : Heap → Outcome Result → Prop where
  | syntaxError (start : Start δ r libs log ready)
      (bad : Runs δ ready (parseSourceModule r src) final (.ok (.error errors))) :
      Trace δ r libs log name src files final (.ok .syntaxError)
  | pending (path : Loaded δ r libs log name src files m loaded h cache)
      (wait : Runs δ h (link r m loaded) final (.ok false)) :
      Trace δ r libs log name src files final (.ok .pending)
  | resolutionError (path : Loaded δ r libs log name src files m loaded h cache)
      (failed : Runs δ h (link r m loaded) final (.error reason))
      (balance : Balanced final (taken h)) :
      Trace δ r libs log name src files final (.ok (.resolutionError loaded reason))
  | evaluated (path : Loaded δ r libs log name src files m loaded h cache)
      (linked : Runs δ h (link r m loaded) openGraph (.ok true))
      (ran : Runs δ openGraph (launch r m) busy (.ok promise))
      (jobs : Audited δ r (directory name src files) cache busy settled resultCache (taken h) final)
      (read : Runs δ settled (poll promise) final answer) :
      Trace δ r libs log name src files final (.ok (match answer with
        | .ok (some _) => .fulfilled
        | .ok none => .pending
        | .error reason => .rejected promise reason))

theorem Trace.reached (iso : δ.host.isolatedWaiters = true)
    (path : Trace δ r libs log name src files h out) : Waiters.Reached δ h := by
  cases path with
  | syntaxError start bad =>
    exact Waiters.Trace.runtime iso bad (start.reached iso)
  | pending loaded ran | resolutionError loaded ran _ =>
    exact Waiters.Trace.runtime iso ran (loaded.reached iso)
  | evaluated loaded linked ran jobs read =>
    exact Waiters.Trace.runtime iso read (jobs.schedule.trace iso
      (Waiters.Trace.runtime iso ran (Waiters.Trace.runtime iso linked (loaded.reached iso))))

def searchFrom (p : RealmLayout.Policies) (libs : List SourceText) (log : Option ObjectId)
    (ready : Heap) (s : Supply) (start : Start (dispatch (RealmLayout.realm p)
      (Deferred.host p.agentSignifier p.agentCanSuspend)) (RealmLayout.realm p) libs log ready)
    (name : JSString) (src : SourceText) (files : Directory) (fuel jobLimit timerLimit : Nat) :
    Search (Trace (dispatch (RealmLayout.realm p) (Deferred.host p.agentSignifier p.agentCanSuspend))
      (RealmLayout.realm p) libs log name src files) := do
  let r := RealmLayout.realm p
  let host := Deferred.host p.agentSignifier p.agentCanSuspend
  let δ := dispatch r host
  let fs := frames r host
  let offered := directory name src files
  let parse ← evaluateWith δ fs fuel {s with utcStep := 1} ready (parseSourceModule r src)
  match parse with
  | ⟨_,.ok (.error _),next,bad⟩ => return ⟨_,_,next,.syntaxError start bad⟩
  | ⟨stored,.ok (.ok m),next,parsed⟩ =>
    let ⟨busy,.ok loaded,s₁,requested⟩ ← evaluateWith δ fs fuel next stored (graph r m)
      | throw "module graph request was abrupt"
    let batch ← service fs r offered fuel jobLimit timerLimit jobLimit [((name,false),m)] s₁ busy
    let ⟨loading⟩ ← batch.audit 0 batch.heap
    have path : Loaded δ r libs log name src files m loaded batch.heap batch.resultCache :=
      .intro start parsed requested loading
    let answer ← evaluateWith δ fs fuel batch.next batch.heap (link r m loaded)
    match answer with
    | ⟨final,.error _,s₂,failed⟩ =>
      let ⟨balance⟩ ← auditCounts final (taken batch.heap)
      return ⟨_,_,s₂,.resolutionError path failed balance⟩
    | ⟨_,.ok false,s₂,wait⟩ => return ⟨_,_,s₂,.pending path wait⟩
    | ⟨openGraph,.ok true,s₂,linked⟩ =>
      let ⟨running,.ok promise,s₃,ran⟩ ← evaluateWith δ fs fuel s₂ openGraph (launch r m)
        | throw "module evaluation did not return a promise"
      let tail ← service fs r offered fuel jobLimit timerLimit jobLimit batch.resultCache s₃ running
      let last ← evaluateWith δ fs fuel tail.next tail.heap (poll promise)
      let ⟨evaluation⟩ ← tail.audit (taken batch.heap) last.heap
      return ⟨_,_,last.next,.evaluated path linked ran evaluation last.proof⟩
  | _ => throw "module parse was abrupt"

def search (p : RealmLayout.Policies) (libs : List SourceText) (setup : Setup p libs)
    (name : JSString) (src : SourceText) (files : Directory) (fuel jobLimit timerLimit : Nat) :
    Search (Trace (dispatch (RealmLayout.realm p) (Deferred.host p.agentSignifier p.agentCanSuspend))
      (RealmLayout.realm p) libs none name src files) := do
  let ⟨ready,.ok true,s,start⟩ ← setup | throw "harness did not complete normally"
  searchFrom p libs none ready s start name src files fuel jobLimit timerLimit

def run (p : RealmLayout.Policies) (libs : List SourceText) (setup : Setup p libs)
    (name : JSString) (src : SourceText) (files : Directory) (fuel jobLimit timerLimit : Nat) :=
  Waiters.checked (δ := dispatch (RealmLayout.realm p) (Deferred.host p.agentSignifier p.agentCanSuspend))
    (search p libs setup name src files fuel jobLimit timerLimit) (fun trace => trace.reached rfl)

def classify {rel : Heap → Outcome Result → Prop} (s : Search rel) : Except String Result :=
  match s with
  | .error msg => .error msg
  | .ok ⟨h,.ok .fulfilled,_,_⟩ => .ok (if Rejections.settled h then .fulfilled else .pending)
  | .ok ⟨_,.ok outcome,_,_⟩ => .ok outcome
  | _ => .error "unexpected module completion"

end Ecma262.Runtime.Runner.Series.ModuleEntry
