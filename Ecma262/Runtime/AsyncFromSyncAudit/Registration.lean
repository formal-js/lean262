module

public import Ecma262.Runtime.AsyncFromSyncAudit.Capability

@[expose] public section

namespace Ecma262.Runtime.AsyncFromSyncAudit
open PromiseAudit PromiseAudit.States HostLayer
open Enumeration (hasDone)
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {h f : Heap} {r caller : Realm} {obj src yes no : ObjectId}
    {opts : ScriptSyntax.Options} {cap : PromiseCapability} {it : IteratorRecord}
    {i : Nat} {v : Value} {done flag : Bool} {s : PromiseState}

theorem read_done (result : h.objects obj = some (hasDone r v done)) :
    Runs (ecmaDispatch caller opts) h (iteratorComplete r obj) h (.ok done) := by
  have read : Runs (ecmaDispatch caller opts) h (get obj (key "done")) h (.ok (.boolean done)) := by
    refine .step (.invoke result (body := ordinaryGet obj (key "done") (.object obj)) rfl ?_) .done
    exact .step (.invoke result (body := .done ((hasDone r v done).base.own (key "done"))) rfl .done) .done
  exact Runs.bind_normal read .done

theorem read_value (result : h.objects obj = some (hasDone r v done)) :
    Runs (ecmaDispatch caller opts) h (iteratorValue obj) h (.ok v) := by
  refine .step (.invoke result (body := ordinaryGet obj (key "value") (.object obj)) rfl ?_) .done
  exact .step (.invoke result (body := .done ((hasDone r v done).base.own (key "value"))) rfl .done) .done

/-- PromiseResolve adopts its argument unchanged if and only if the
intrinsic comparison succeeds on this path. The constructor property
is obtained through real inheritance. -/
theorem intrinsic (live : PromiseAudit.Installed r h i) (cell : h.objects src = some (plain r s)) :
    Runs (ecmaDispatch caller opts) h (promiseResolve r r.promiseConstructor (.object src)) h
      (.ok src) := by
  let k := key "constructor"
  have ctor : Runs (ecmaDispatch caller opts) h (get src k) h (.ok (.object r.promiseConstructor)) := by
    refine .step (.invoke cell (body := ordinaryGet src k (.object src)) rfl ?_) .done
    refine .step (.invoke cell (body := .done none) rfl .done) ?_
    refine .step (.invoke cell (body := .done (some r.promiseProto)) rfl .done) ?_
    refine .step (.invoke live.proto (body := ordinaryGet r.promiseProto k (.object src)) rfl ?_) .done
    exact .step (.invoke live.proto (body := .done ((PromiseAudit.inherited r i).base.own k)) rfl .done) .done
  have branded : Runs (ecmaDispatch caller opts) h (isPromise (.object src)) h (.ok true) :=
    .step (.read cell) .done
  unfold promiseResolve
  apply Runs.bind_normal branded
  simp only [ite_true]
  apply Runs.bind_normal (p := requireObject (.object src)) (a := src) .done
  apply Runs.bind_normal ctor
  simp only [ite_true]
  exact .done

def selected (guard : Bool) (no : ObjectId) : Option JobCallback :=
  if guard then some ⟨no,none⟩ else none

def posted (r : Realm) (h : Heap) (s : PromiseState) (cap : PromiseCapability)
    (src yes no : ObjectId) (guard : Bool) :=
  match s with
  | .pending .. => h
  | .fulfilled v => Fields.posted h (.reaction ⟨some cap,false,some ⟨yes,none⟩⟩ v) (some r)
  | .rejected e => Fields.posted (Rejections.event h src .handle)
      (.reaction ⟨some cap,true,selected guard no⟩ e) (if guard then some r else none)

def registered (r : Realm) (h : Heap) (s : PromiseState) (cap : PromiseCapability)
    (src yes no : ObjectId) (guard : Bool) :=
  (posted r h s cap src yes no guard).set src (Rejections.marked (plain r s) s
    (some cap) (some ⟨yes,none⟩) (selected guard no))

/-- Pending wrappers get two reactions. Already-settled wrappers produce
one job. An absent rejection handler produces a null-realm thrower job. -/
theorem attach (cell : h.objects src = some (plain r s))
    (onYes : Code r h yes (.promiseClosure (.unwrap done))) (guard : Bool)
    (onNo : guard = true → Code r h no (.promiseClosure (.closeIterator it))) (cap : PromiseCapability) :
    Runs (ecmaDispatch caller opts) h
      (AsyncFn.attach r cap src yes (if guard then .object no else .undefined))
      (registered r h s cap src yes no guard) (.ok (.object cap.promise)) := by
  let δ := ecmaDispatch caller opts
  have rejection : Runs δ h (promiseHandler r.browser (if guard then .object no else .undefined)) h
      (.ok (selected guard no)) := by
    cases guard
    · exact .done
    · exact callback (onNo rfl)
  have action : Rejections.schedule δ r (Rejections.handleStart h src ⟨s,false⟩)
      (posted r h s cap src yes no guard) s (some cap) (some ⟨yes,none⟩) (selected guard no) := by
    cases s with
    | pending => rfl
    | fulfilled => exact enqueue onYes _ _ _
    | rejected =>
      cases guard
      · exact .step .enqueuePromise .done
      · have keep : Extends h (Rejections.event h src .handle) := ⟨fun _ _ x => x,fun _ _ x => x⟩
        exact enqueue (keep.thenCode (onNo rfl)) _ _ _
  unfold AsyncFn.attach
  refine Runs.bind_normal (a := .object cap.promise) (h' := registered r h s cap src yes no guard)
    ?_ .done
  exact Rejections.then_iff.mpr ⟨rfl,_,_,_,_,_,_,callback onYes,rejection,cell,rfl,_,action,rfl,rfl⟩

def prepared (r : Realm) (h : Heap) (it : IteratorRecord) (yes no : ObjectId) (done guard : Bool) :=
  let first := PromiseAudit.close h r yes (.unwrap done) 1
  if guard then PromiseAudit.close first r no (.closeIterator it) 1 else first

def scheduled (r : Realm) (h : Heap) (s : PromiseState) (cap : PromiseCapability)
    (it : IteratorRecord) (src yes no : ObjectId) (done flag : Bool) :=
  let guard := !done && flag
  registered r (prepared r h it yes no done guard) s cap src yes no guard

theorem schedule (live : PromiseAudit.Installed r h i) (cell : h.objects src = some (plain r s))
    (result : h.objects obj = some (hasDone r (.object src) done))
    (fresh : h.objects yes = none) (other : h.objects no = none) (apart : no ≠ yes)
    (cap : PromiseCapability) (it : IteratorRecord) (flag : Bool) :
    Runs (ecmaDispatch caller opts) h (asyncFromSyncIteratorContinuation r obj cap it flag)
      (scheduled r h s cap it src yes no done flag) (.ok (.object cap.promise)) := by
  let δ := ecmaDispatch caller opts
  let first := PromiseAudit.close h r yes (.unwrap done) 1
  let guard := !done && flag
  have resolved := intrinsic (caller := caller) (opts := opts) live cell
  have wrap : Runs δ h (AsyncFn.closeOnError r it guard (promiseResolve r r.promiseConstructor
      (.object src))) h (.ok src) := by
    unfold AsyncFn.closeOnError
    split
    · exact Runs.bind_normal resolved.capture .done
    · exact resolved
  have ext : Extends h first := Extends.closure fresh _ _ _
  have onYes : Code r first yes (.promiseClosure (.unwrap done)) :=
    (closure_entry (closed h r yes (.unwrap done) 1)).code
  unfold asyncFromSyncIteratorContinuation
  apply Runs.bind_normal (read_done (caller := caller) (opts := opts) result).capture
  apply Runs.bind_normal (read_value (caller := caller) (opts := opts) result).capture
  apply Runs.bind_normal wrap.capture
  apply Runs.bind_normal (create_closure (caller := caller) (opts := opts) r (.unwrap done) 1 fresh)
  unfold scheduled prepared
  generalize (!done && flag) = action
  cases action with
  | false => exact attach (it := it) (ext.1 _ _ cell) onYes false (by intro h;contradiction) cap
  | true =>
    have vacant : first.objects no = none := (unchanged _ _ _ _ _ apart).trans other
    have stable := Extends.closure vacant r (.closeIterator it) 1
    simp only [ite_true,Bind.bind]
    apply Runs.bind_normal (create_closure (caller := caller) (opts := opts) r (.closeIterator it) 1 vacant)
    exact attach ((ext.trans stable).1 _ _ cell) (stable.thenCode onYes) true
      (fun _ => (closure_entry (closed first r no (.closeIterator it) 1)).code) cap

end Ecma262.Runtime.AsyncFromSyncAudit
