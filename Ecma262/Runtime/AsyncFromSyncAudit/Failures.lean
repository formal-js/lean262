module

public import Ecma262.Runtime.AsyncFromSyncAudit.Capability

@[expose] public section

namespace Ecma262.Runtime.AsyncFromSyncAudit
open PromiseAudit PromiseAudit.States
open Enumeration (publish hasDone)
open RealmStages (Clear)
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {δ : Dispatch} {h mid f : Heap} {r caller : Realm} {fn obj err g : ObjectId}
    {opts : ScriptSyntax.Options} {cap : PromiseCapability} {id : RecordId}
    {i j k : Nat} {v : Value} {it : IteratorRecord}

/-- A missing method, in the minimal case of a null-prototype object. -/
def bare : Cell := {base := Ordinary.create none}

theorem absent (r : Realm) (live : h.objects obj = some bare) (name : Key) :
    Runs (ecmaDispatch caller opts) h (getMethod r (.object obj) name) h (.ok none) := by
  have read : Runs (ecmaDispatch caller opts) h (get obj name) h (.ok .undefined) := by
    refine .step (.invoke live (body := ordinaryGet obj name (.object obj)) rfl ?_) .done
    refine .step (.invoke live (body := .done none) rfl .done) ?_
    exact .step (.invoke live (body := .done none) rfl .done) .done
  unfold getMethod
  exact Runs.bind_normal (p := getV r (.object obj) name) read .done

theorem close_absent (r : Realm) (live : h.objects it.iterator = some bare) (pending : Outcome α) :
    Runs (ecmaDispatch caller opts) h (it.close r pending) h pending := by
  have nope := absent (caller := caller) (opts := opts) r live (key "return")
  let inner : Program (Option Value) := do
    let some method ← getMethod r (.object it.iterator) (key "return") | return none
    let value ← call (.object method) (.object it.iterator)
    return some (← Program.done value)
  have ok : Runs (ecmaDispatch caller opts) h inner h (.ok none) := Runs.bind_normal nope .done
  unfold IteratorRecord.close IteratorRecord.closeWith
  apply Runs.bind_normal ok.capture
  rcases pending with (_|_|_)|_ <;> exact .done

/-- Failed IteratorClose is itself the rejection reason. No second
TypeError replaces it, and the value argument is immaterial. -/
theorem close_failed (arg : Option Value) {why : Value}
    (missing : Runs (ecmaDispatch caller opts) h
      (getMethod r (.object it.iterator) (key "throw")) mid (.ok none))
    (failed : Runs (ecmaDispatch caller opts) mid (it.close r (.ok ())) f (.error (.thrown why)))
    (ready : Cap r f cap id) :
    Runs (ecmaDispatch caller opts) h (AsyncFn.throwWith r cap it arg)
      (delivered r f cap.promise id true why) (.ok (.object cap.promise)) := by
  unfold AsyncFn.throwWith
  apply Runs.bind_normal missing.capture
  apply Runs.bind_normal failed.capture
  exact Runs.bind_normal .done (Runs.bind_normal (ready.reject why) .done)

def typeRejection (r : Realm) (h : Heap) (cap : PromiseCapability) (id : RecordId) (err : ObjectId) :=
  delivered r (h.set err (errorCell (r.errorProto (.native .typeError)))) cap.promise id true (.object err)

theorem missing_throw (arg : Option Value) (ready : Cap r h cap id)
    (live : h.objects it.iterator = some bare) (free : h.objects err = none) :
    Runs (ecmaDispatch caller opts) h (AsyncFn.throwWith r cap it arg)
      (typeRejection r h cap id err) (.ok (.object cap.promise)) := by
  obtain ⟨make,reject,_⟩ := ready.typeError (caller := caller) (opts := opts) free
  unfold AsyncFn.throwWith
  apply Runs.bind_normal (absent (caller := caller) (opts := opts) r live (key "throw")).capture
  apply Runs.bind_normal (close_absent (caller := caller) (opts := opts) (it := it) r live (.ok ())).capture
  exact Runs.bind_normal make (Runs.bind_normal reject .done)

theorem missing_return (arg : Option Value) (ready : Cap r h cap id)
    (live : h.objects it.iterator = some bare) (free : h.objects obj = none)
    (p : NoThen r h) :
    let result := publish r h obj (arg.getD .undefined) true
    Runs (ecmaDispatch caller opts) h (AsyncFn.returnWith r cap it arg)
      (delivered r result cap.promise id false (.object obj)) (.ok (.object cap.promise)) := by
  intro result
  have delivered := publish_extends free r (arg.getD .undefined) true
  have resolve := (ready.keep delivered).resolveResult (caller := caller) (opts := opts)
    (obj := obj) (v := arg.getD .undefined) (done := true) (p.keep delivered) (Heap.get_set _ _ _)
    (ContainerIterators.decidedFresh free ready.pending).symm
  unfold AsyncFn.returnWith
  apply Runs.bind_normal (absent (caller := caller) (opts := opts) r live (key "return")).capture
  apply Runs.bind_normal (ContainerIterators.result caller opts {} none free r (arg.getD .undefined) true)
  exact Runs.bind_normal resolve .done

/-- Missing throw first runs IteratorClose, which can itself fail. This
execution takes the normal cleanup branch and then rejects a new promise
with a newly allocated TypeError, even when an argument was supplied. -/
theorem public_throw (method : Code r h fn (.asyncIterator .throwValue))
    (live : h.objects g = some (wrapper r it)) (src : h.objects it.iterator = some bare)
    (proto : PromiseAudit.Installed r h i) (clear : Clear ⟨h,k⟩) (free : vacant h j) (args : List Value) :
    ∃ f, Runs (ecmaDispatch caller opts) h (call (.object fn) (.object g) args)
      f (.ok (.object ⟨k+1⟩)) ∧
      f.objects ⟨k+1⟩ = some (plain r (.rejected (.object ⟨k+4⟩))) ∧
      f.objects ⟨k+4⟩ = some (errorCell (r.errorProto (.native .typeError))) ∧
      f.objects g = some (wrapper r it) ∧ f.contexts = h.contexts := by
  obtain ⟨ext,ready,room,_⟩ := prepare proto clear free fn
  have fresh := room ⟨k+4⟩ (Nat.le_refl _)
  have run := missing_throw (caller := caller) (opts := opts) (it := it) args.head?
    ready (ext.1 _ _ src) fresh
  obtain ⟨_,_,made,done⟩ := ready.typeError (caller := caller) (opts := opts) fresh
  have keep := (Extends.add fresh (errorCell (r.errorProto (.native .typeError)))).1 _ _ (ext.1 _ _ live)
  have apart : g ≠ (capAt k).promise := by
    intro eq
    have seen := ext.1 _ _ live
    rw [eq,ready.pending] at seen
    cases seen
  refine ⟨_,via_builtin (op := .interrupt) method live rfl proto clear free args run,done,made,?_,rfl⟩
  exact (Heap.get_other _ _ _ _ apart).trans keep

theorem public_return (method : Code r h fn (.asyncIterator .returnValue))
    (live : h.objects g = some (wrapper r it)) (src : h.objects it.iterator = some bare)
    (p : NoThen r h) (proto : PromiseAudit.Installed r h i) (clear : Clear ⟨h,k⟩)
    (free : vacant h j) (args : List Value) :
    ∃ f, Runs (ecmaDispatch caller opts) h (call (.object fn) (.object g) args)
      f (.ok (.object ⟨k+1⟩)) ∧
      f.objects ⟨k+1⟩ = some (plain r (.fulfilled (.object ⟨k+4⟩))) ∧
      f.objects ⟨k+4⟩ = some (hasDone r (args.head?.getD .undefined) true) ∧
      f.contexts = h.contexts := by
  obtain ⟨ext,ready,room,_⟩ := prepare proto clear free fn
  have fresh := room ⟨k+4⟩ (Nat.le_refl _)
  have run := missing_return (caller := caller) (opts := opts) (it := it) args.head?
    ready (ext.1 _ _ src) fresh (p.keep ext)
  refine ⟨_,via_builtin (op := .stop) method live rfl proto clear free args run,Heap.get_set _ _ _,?_,rfl⟩
  exact (Heap.get_other _ _ _ _ (ContainerIterators.decidedFresh fresh ready.pending).symm).trans
    (Heap.get_set _ _ _)

end Ecma262.Runtime.AsyncFromSyncAudit
