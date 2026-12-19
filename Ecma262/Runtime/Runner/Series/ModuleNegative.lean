module

public import Ecma262.Runtime.Runner.Series.ModulesProof

@[expose] public section

namespace Ecma262.Runtime.Runner.Series.ModuleNegative
open ModuleEntry
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

inductive Phase where
  | resolution | runtime

/-- Import failures and linking errors precede Evaluate. Only a
rejection of the returned evaluation promise counts at runtime. -/
def failure : Phase → ModuleEntry.Result → Option (ObjectId × Abrupt)
  | .resolution, .resolutionError loaded reason => some (loaded,reason)
  | .runtime, .rejected promise reason => some (promise,reason)
  | _, _ => none

def inspect (r : Realm) (reason : Abrupt) (expected : JSString) : Program Bool := do
  Program.issue (.replaceContexts [{realm := r}])
  let value ← thrownValue r reason
  Negative.inspect expected (some (.ok (.throw value)))

inductive Trace (δ : Dispatch) (r : Realm) (libs : List SourceText)
    (name : JSString) (src : SourceText) (files : Deferred.Directory)
    (phase : Phase) (expected : JSString) : Heap → Outcome (Option ObjectId) → Prop where
  | wrong (run : ModuleEntry.Trace δ r libs none name src files h (.ok result))
      (absent : failure phase result = none) :
      Trace δ r libs name src files phase expected h (.ok none)
  | examined (run : ModuleEntry.Trace δ r libs none name src files h (.ok result))
      (found : failure phase result = some (promise,reason))
      (checked : Runs δ h (inspect r reason expected) f out)
      (balance : Deferred.Balanced f (Deferred.taken h)) :
      Trace δ r libs name src files phase expected f
        (match out with
        | .ok true => .ok (some promise)
        | .ok false => .ok none
        | .error e => .error e)

theorem Trace.reached (iso : δ.host.isolatedWaiters = true)
    (path : Trace δ r libs name src files phase expected h out) : Waiters.Reached δ h := by
  cases path with
  | wrong run _ => exact run.reached iso
  | examined run _ checked _ => exact Waiters.Trace.runtime iso checked (run.reached iso)

def search (p : RealmLayout.Policies) (libs : List SourceText) (setup : ModuleEntry.Setup p libs)
    (name : JSString) (src : SourceText) (files : Deferred.Directory)
    (phase : Phase) (expected : JSString) (fuel jobLimit timerLimit : Nat) :
    Search (Trace (dispatch (RealmLayout.realm p) (Deferred.host p.agentSignifier p.agentCanSuspend))
      (RealmLayout.realm p) libs name src files phase expected) := do
  let r := RealmLayout.realm p
  let host := Deferred.host p.agentSignifier p.agentCanSuspend
  let ⟨h,.ok result,s,proof⟩ ← ModuleEntry.search p libs setup name src files fuel jobLimit timerLimit
    | throw "unexpected module completion"
  match found : failure phase result with
  | none => return ⟨_,_,s,.wrong proof found⟩
  | some (_,reason) =>
    let ans ← evaluateWith (dispatch r host) (frames r host) fuel s h (inspect r reason expected)
    let ⟨balance⟩ ← Deferred.auditCounts ans.heap (Deferred.taken h)
    return ⟨_,_,ans.next,.examined proof found ans.proof balance⟩

def run (p : RealmLayout.Policies) (libs : List SourceText) (setup : ModuleEntry.Setup p libs)
    (name : JSString) (src : SourceText) (files : Deferred.Directory)
    (phase : Phase) (expected : JSString) (fuel jobLimit timerLimit : Nat) :=
  Waiters.checked (δ := dispatch (RealmLayout.realm p) (Deferred.host p.agentSignifier p.agentCanSuspend))
    (search p libs setup name src files phase expected fuel jobLimit timerLimit)
    (fun trace => trace.reached rfl)

/-- Direct observation by the host is not a call to PerformPromiseThen.
The event history must be balanced or lack just the handle notification
of the particular promise consumed by this host. The heap is unchanged. -/
def quiet (h : Heap) (promise : ObjectId) : Bool :=
  synchronous {h with rejectionEvents := []} &&
    (Rejections.check [] h.rejectionEvents ||
     Rejections.check [] (h.rejectionEvents ++ [(promise,true)]))

theorem quiet_iff : quiet h promise = true ↔
    synchronous {h with rejectionEvents := []} = true ∧
    (Rejections.Balanced [] h.rejectionEvents ∨
     Rejections.Balanced [] (h.rejectionEvents ++ [(promise,true)])) := by
  simp only [quiet,Bool.and_eq_true,Bool.or_eq_true,Rejections.check_iff]

def classify {rel : Heap → Outcome (Option ObjectId) → Prop} : Search rel → Negative.Verdict
  | .error why => .failed why
  | .ok ⟨h,.ok (some promise),_,_⟩ => if quiet h promise then .matched else .pending
  | .ok ⟨_,.ok none,_,_⟩ => .mismatch
  | .ok ⟨_,.error _,_,_⟩ => .abrupt

theorem classified {rel : Heap → Outcome (Option ObjectId) → Prop} {s : Search rel}
    (ok : classify s = .matched) :
    ∃ h promise, quiet h promise = true ∧ rel h (.ok (some promise)) := by
  unfold classify at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact ⟨_,_,by assumption,by assumption⟩

theorem inspected (ok : Runs δ h (inspect r reason expected) f (.ok true)) :
    ∃ start thrown err ctor mid,
      Runs δ h (Program.issue (.replaceContexts [{realm := r}])) start (.ok ()) ∧
      Runs δ start (thrownValue r reason) thrown (.ok (.object err)) ∧
      Runs δ thrown (get err (key "constructor")) mid (.ok (.object ctor)) ∧
      Runs δ mid (get ctor (key "name")) f (.ok (.string expected)) := by
  obtain ⟨_,_,enter,rest⟩ := Series.split ok
  obtain ⟨_,_,reify,read⟩ := Series.split rest
  obtain ⟨_,_,_,same,ctor,name⟩ := Negative.inspected read
  cases same
  exact ⟨_,_,_,_,_,enter,reify,ctor,name⟩

theorem failure_iff :
    failure phase result = some (promise,reason) ↔
      (phase = .resolution ∧ result = .resolutionError promise reason) ∨
      (phase = .runtime ∧ result = .rejected promise reason) := by
  cases phase <;> cases result <;> simp [failure]

theorem Trace.observed (trace : Trace δ r libs name src files phase expected f (.ok (some promise))) :
    ∃ h result reason,
      ModuleEntry.Trace δ r libs none name src files h (.ok result) ∧
      failure phase result = some (promise,reason) ∧ Runs δ h (inspect r reason expected) f (.ok true) := by
  generalize eq : (Except.ok (some promise) : Outcome (Option ObjectId)) = res at trace
  cases trace with
  | wrong => cases eq
  | examined run found checked _balance =>
    rename_i out
    cases out with
    | error => cases eq
    | ok value =>
      cases value with
      | false => cases eq
      | true =>
        cases eq
        exact ⟨_,_,_,run,found,checked⟩

theorem match_sound (ok : classify (run p libs setup name src files phase expected
    fuel jobLimit timerLimit) = .matched) :
    let r := RealmLayout.realm p
    let δ := dispatch r (Deferred.host p.agentSignifier p.agentCanSuspend)
    ∃ h result promise reason start thrown err ctor mid final,
      ModuleEntry.Trace δ r libs none name src files h (.ok result) ∧
      ((phase = .resolution ∧ result = .resolutionError promise reason) ∨
       (phase = .runtime ∧ result = .rejected promise reason)) ∧
      Runs δ h (Program.issue (.replaceContexts [{realm := r}])) start (.ok ()) ∧
      Runs δ start (thrownValue r reason) thrown (.ok (.object err)) ∧
      Runs δ thrown (get err (key "constructor")) mid (.ok (.object ctor)) ∧
      Runs δ mid (get ctor (key "name")) final (.ok (.string expected)) ∧
      quiet final promise = true ∧
      Nonempty (Memory.ExecutionWitness (Waiters.execution p.agentSignifier final)) := by
  obtain ⟨_,_,idle,trace,verified⟩ := classified ok
  obtain ⟨_,_,_,first,found,read⟩ := trace.observed
  obtain ⟨_,_,_,_,_,enter,reify,ctor,prop⟩ := inspected read
  exact ⟨_,_,_,_,_,_,_,_,_,_,first,failure_iff.mp found,enter,reify,ctor,prop,idle,⟨verified.witness⟩⟩

end Ecma262.Runtime.Runner.Series.ModuleNegative
