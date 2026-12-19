import Ecma262.Runtime.JobCallback.Laws
import Ecma262.Runtime.PromiseJobs
import Ecma262.Runtime.WeakProcessing
import Ecma262.Runtime.SortPolicy

namespace Checks.JobCallback
open Ecma262 Ecma262.Runtime

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable (r : Realm) {δ : Dispatch} {h h' : Heap} {fn o : ObjectId}

def window := {r with browser := true, hostDefined := some 41}
def frame : ExecutionContext := {realm := window r}
def entered (h : Heap) := {h with contexts := frame r :: h.contexts}
def saved (fn : ObjectId) : JobCallback := ⟨fn,some 41⟩
def callable : Cell := {base := Ordinary.create none, flavor := .hostExotic, callable := true}

/-- A browser example with one incumbent realm. Make captures an opaque
handle to it at registration. On delivery the host installs the context
only for callbacks carrying that handle, then pops it after Call. -/
def hooks : Host where
  makeJobCallback _ := do
    return (← Program.issue .contexts).head?.bind (·.realm.hostDefined)
  enterJobCallback cb _ _ := do
    if cb.hostDefined = some 41 then
      Program.issue (.replaceContexts (frame r :: (← Program.issue .contexts)))
      return some 41
    return none
  leaveJobCallback _ _ _ prior _ := do
    if prior = some 41 then
      Program.issue (.replaceContexts (← Program.issue .contexts).tail)

def browser (result : Outcome Value) : Dispatch where
  host := hooks r
  body := fun stack _ _ m =>
    match m with
    | .call .. =>
      if (stack.head?.bind (·.realm.hostDefined)) = some 41 then some (.endWith result)
      else some (.raise .typeError)
    | _ => none

theorem before_enqueue (fn : ObjectId) (out : Outcome Value) :
    Runs (browser r out) (entered r h) (hostMakeJobCallback true fn)
      (entered r h) (.ok (saved fn)) :=
  .step (.makeJobCallback (.step .contexts .done)) .done

theorem ignore_hooks (fn : ObjectId) (cb : JobCallback) (recv : Value) (args : List Value) :
    Runs δ h (hostMakeJobCallback false fn) h (.ok {callback := fn}) ∧
    hostCallJobCallback false cb recv args = call (.object cb.callback) recv args :=
  ⟨.done,rfl⟩

theorem delivery (present : h.objects fn = some callable)
    (recv : Value) (args : List Value) (out : Outcome Value) :
    Runs (browser r out) h (hostCallJobCallback true (saved fn) recv args) h out := by
  refine JobCallback.browser_call.mpr ⟨entered r h,some 41,entered r h,?_,?_,?_⟩
  · exact .step .contexts (.step .replaceContexts .done)
  · exact .step (.read present) (.step (.invoke present (body := .endWith out) rfl .done) .done)
  · exact .step .contexts (.step .replaceContexts .done)

theorem pending (yes no : ObjectId)
    (a : h.objects yes = some callable) (b : h.objects no = some callable)
    (pending : h.objects o = some {base := Ordinary.create none, promise := some {}}) :
    let next : PromiseState :=
      .pending [⟨none,false,some (saved yes)⟩] [⟨none,true,some (saved no)⟩]
    Runs (browser r (.ok .undefined)) (entered r h)
      (performPromiseThen (window r) o (.object yes) (.object no))
      ((entered r h).set o {base := Ordinary.create none, promise := some ⟨next,true⟩})
      (.ok .undefined) := by
  intro next
  refine .step (.read a) (.step (.makeJobCallback (.step .contexts .done)) ?_)
  refine .step (.read b) (.step (.makeJobCallback (.step .contexts .done)) ?_)
  exact .step (.read pending) (.step .resolve (.step (.write pending) .done))

theorem reaction (present : h.objects fn = some callable) (v answer : Value) :
    Runs (browser r (.ok answer)) h
      (runPromiseJob (window r) (.reaction ⟨none,false,some (saved fn)⟩ v))
      h (.ok none) := by
  apply Runs.bind_normal (delivery r present .undefined [v] (.ok answer)).capture
  exact .done

theorem thenable (thenable : ObjectId) (answer : Value)
    (created : Runs (browser r (.ok answer)) h (createResolvingFunctions (window r) promise)
      h' (.ok (resolve,reject))) (present : h'.objects fn = some callable) :
    Runs (browser r (.ok answer)) h
      (runThenable (window r) promise thenable (saved fn)) h' (.ok answer) := by
  apply Runs.bind_normal created
  apply Runs.bind_normal (delivery r present (.object thenable)
    [.object resolve,.object reject] (.ok answer)).capture
  exact .done

theorem register_after_allocation (present : h.objects fn = some callable)
    (protoRun : Runs (browser r result) h
      (getPrototypeFromConstructor (window r) ctor (fun realm => realm.weakProto .registry))
      (entered r h') (.ok proto))
    (fresh : h'.objects o = none) :
    let initial := registryBeforeCapture (window r) proto
    let ready : Cell := {
      base := Ordinary.create (some proto)
      realm := some (window r)
      finalization := some {callback := saved fn}}
    Runs (browser r result) h
      (finalizationRegistryConstructor (window r) (some ctor) (.object fn))
      (((entered r h').set o initial).set o ready) (.ok o) := by
  intro initial ready
  refine .step (.read present) ?_
  apply Runs.bind_normal protoRun
  refine .step (.alloc fresh) (.step (.makeJobCallback (.step .contexts .done)) ?_)
  exact .step (.read (Heap.get_set ..)) (.step (.write (Heap.get_set ..)) .done)

def registry (fn : ObjectId) (cells : List FinalizationCell) : Cell :=
  {base := Ordinary.create none, realm := some (window r), finalization := some ⟨saved fn,cells⟩}

theorem cleanup_throw (held err : Value)
    (reg : h.objects o = some (registry r fn [⟨none,held,none⟩]))
    (present : (h.set o (registry r fn [])).objects fn = some callable) :
    Runs (browser r (.error (.thrown err))) h (cleanupFinalizationRegistry o)
      (h.set o (registry r fn [])) (.error (.thrown err)) := by
  refine .step (.read reg) (.step .resolve (.loop (.abrupt (err := .thrown err) ?_) .done))
  refine .step (.read reg) (.step .resolve ?_)
  refine .step (.chooseCleared (i := 0) (cell := ⟨none,held,none⟩) rfl rfl) ?_
  refine .step .resolve (.step (.write reg) ?_)
  exact Runs.bind_abrupt (k := fun _ => .done (Sum.inl () : Unit ⊕ Unit)) (delivery r present .undefined [held] (.error (.thrown err)))

/-- Host execution can transiently modify an array during comparison.
The sort policy sees the write even though the hook restores the cell. -/
theorem temporary_change (before after : Cell) (present : h.objects o = some before)
    (changed : before ≠ after) :
    let host := {δ.host with makeJobCallback := fun _ => do
      write o after
      write o before
      return none}
    Sort.Modified {δ with host} o h (hostMakeJobCallback true fn)
      ((h.set o after).set o before) (.ok {callback := fn}) := by
  intro host
  refine .inMakeCallback (data := none) (.changed (.write present) ?_
    (.step (.write (Heap.get_set ..)) .done)) .done
  rw [present,Heap.get_set]
  exact fun eq => changed (Option.some.inj eq)

end Checks.JobCallback
