module

public import Ecma262.Runtime.AsyncFromSyncAudit.Jobs

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AsyncFromSyncAudit
open PromiseAudit PromiseAudit.States
open RealmStages (Clear)
open Enumeration (hasDone)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {h mid f : Heap} {r caller : Realm} {g fn obj src identity err : ObjectId}
    {opts : ScriptSyntax.Options} {cap : PromiseCapability} {id : RecordId}
    {i j k : Nat} {s : PromiseState} {v : Value} {it : IteratorRecord} {done : Bool}

theorem failed_next (arg : Option Value) (why : Value)
    (failed : Runs (ecmaDispatch caller opts) h (call it.nextMethod (.object it.iterator) arg.toList)
      mid (.error (.thrown why)))
    (live : mid.objects g = some cell)
    (ready : Cap r (mid.set g {cell with syncIterator := some it.finish}) cap id) :
    let changed := mid.set g {cell with syncIterator := some it.finish}
    Runs (ecmaDispatch caller opts) h (AsyncFn.nextWith r g cap it arg)
      (delivered r changed cap.promise id true why) (.ok (.object cap.promise)) := by
  intro changed
  have next : Runs (ecmaDispatch caller opts) h (it.next arg) mid
      (.ok (it.finish,.error (.thrown why))) := Runs.bind_normal failed.capture .done
  unfold AsyncFn.nextWith
  apply Runs.bind_normal next
  refine .step (.read live) (.step (.write live) ?_)
  exact Runs.bind_normal .done (Runs.bind_normal .done (Runs.bind_normal (ready.reject why) .done))

private theorem update (ready : Cap r h cap id) (live : h.objects g = some (wrapper r it)) :
    Cap r (h.set g (wrapper r it.finish)) cap id := by
  have diff : cap.promise ≠ g := by
    intro eq
    have cell := ready.pending
    rw [eq,live] at cell
    cases cell
  have preserveFn {op : Builtin} {x : ObjectId} (code : Code r h x op) :
      Code r (h.set g (wrapper r it.finish)) x op := by
    apply preserve code
    apply Heap.get_other
    intro eq
    subst x
    obtain ⟨_,seen,flavor,_⟩ := code.live
    cases seen.symm.trans live
    contradiction
  exact ⟨(h.get_other _ _ _ diff).trans ready.pending,
    ⟨preserveFn ready.pair.resolve,preserveFn ready.pair.reject⟩,ready.openPair⟩

/-- GetIteratorDirect can cache undefined as the next method. Its first
use fails, marks the saved record done and rejects the returned promise. -/
theorem missing_next (method : Code r h fn (.asyncIterator .next))
    (live : h.objects g = some (wrapper r it)) (missing : it.nextMethod = .undefined)
    (proto : PromiseAudit.Installed r h i) (clear : Clear ⟨h,k⟩) (free : vacant h j) (args : List Value) :
    ∃ f, Runs (ecmaDispatch caller opts) h (call (.object fn) (.object g) args)
      f (.ok (.object ⟨k+1⟩)) ∧
      f.objects ⟨k+1⟩ = some (plain r (.rejected (.object ⟨k+4⟩))) ∧
      f.objects ⟨k+4⟩ = some (errorCell (r.errorProto (.native .typeError))) ∧
      f.objects g = some (wrapper r it.finish) ∧ f.contexts = h.contexts := by
  let start := finish r (entered r fn h) k j
  let prior := start.set g (wrapper r it.finish)
  let e : ObjectId := ⟨k+4⟩
  let last := typeRejection r prior (capAt k) ⟨j+1⟩ e
  let δ := ecmaDispatch caller opts
  obtain ⟨ext,ready,room,_⟩ := prepare proto clear free fn
  have seen := ext.1 _ _ live
  have post := update ready seen
  have fresh : start.objects e = none := room e (Nat.le_refl _)
  have still : prior.objects e = none :=
    (start.get_other _ _ _ (ContainerIterators.decidedFresh fresh seen).symm).trans fresh
  obtain ⟨make,reject,made,done⟩ := post.typeError (caller := caller) (opts := opts) still
  have failed : Runs δ start (it.next args.head?) start (.ok (it.finish,.error (.fault .typeError))) := by
    unfold IteratorRecord.next
    rw [missing];exact .done
  have body : Runs δ start (AsyncFn.nextWith r g (capAt k) it args.head?) last
      (.ok (.object (capAt k).promise)) := by
    unfold AsyncFn.nextWith
    apply Runs.bind_normal failed
    refine .step (.read seen) (.step (.write seen) ?_)
    exact Runs.bind_normal .done (Runs.bind_normal make (Runs.bind_normal reject .done))
  have diff : g ≠ (capAt k).promise := by
    intro eq
    rw [eq,ready.pending] at seen
    cases seen
  refine ⟨_,via_builtin (op := .next) method live rfl proto clear free args body,done,made,?_,rfl⟩
  exact (Heap.get_other _ _ _ _ diff).trans
    ((prior.get_other _ _ _ (ContainerIterators.decidedFresh fresh seen)).trans (start.get_set _ _))

/-- The source's cached next method can be a borrowed identity method.
This gives a concrete synchronous next call for any iterator result. -/
def source (obj identity : ObjectId) : IteratorRecord := ⟨obj,.object identity,false⟩

theorem identity_next (ok : Code r h identity (.asyncIterator .identity)) (obj : ObjectId)
    (arg : Option Value) :
    Runs (ecmaDispatch caller opts) h ((source obj identity).next arg) h
      (.ok (source obj identity,.ok obj)) := by
  have callId : Runs (ecmaDispatch caller opts) h (call (.object identity) (.object obj) arg.toList)
      h (.ok (.object obj)) :=
    (ok.call_iff _ _).mpr (active_normal.mpr ⟨entered r identity h,.done,rfl⟩)
  exact Runs.bind_normal callId.capture .done

def afterNext (r : Realm) (h : Heap) (fn obj identity src : ObjectId) (k j : Nat)
    (s : PromiseState) (done : Bool) : Heap :=
  let start := finish r (entered r fn h) k j
  let f := scheduled r start s (capAt k) (source obj identity) src ⟨k+4⟩ ⟨k+5⟩ done true
  {f with contexts := h.contexts}

theorem public_next (method : Code r h fn (.asyncIterator .next))
    (live : h.objects g = some (wrapper r (source obj identity)))
    (getResult : Code r h identity (.asyncIterator .identity))
    (result : h.objects obj = some (hasDone r (.object src) done))
    (cell : h.objects src = some (plain r s)) (proto : PromiseAudit.Installed r h i)
    (clear : Clear ⟨h,k⟩) (free : vacant h j) (args : List Value) :
    Runs (ecmaDispatch caller opts) h (call (.object fn) (.object g) args)
      (afterNext r h fn obj identity src k j s done) (.ok (.object ⟨k+1⟩)) := by
  let start := finish r (entered r fn h) k j
  obtain ⟨ext,_,room,_⟩ := prepare proto clear free fn
  apply via_builtin (op := .next) (k := k) (j := j) (f := scheduled r start s (capAt k)
    (source obj identity) src ⟨k+4⟩ ⟨k+5⟩ done true) method live rfl proto clear free
  have next := identity_next (caller := caller) (opts := opts) (ext.thenCode getResult) obj args.head?
  change Runs _ _ (AsyncFn.nextWith _ _ _ _ _) _ _
  unfold AsyncFn.nextWith
  apply Runs.bind_normal next
  exact schedule (ext.installed proto) (ext.1 _ _ cell) (ext.1 _ _ result)
    (room ⟨k+4⟩ (Nat.le_refl _)) (room ⟨k+5⟩ (Nat.le_succ _)) (by simp) _ _ _

end Ecma262.Runtime.AsyncFromSyncAudit
