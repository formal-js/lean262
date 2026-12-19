module

public import Ecma262.Runtime.DisposalAudit.Job
public import Ecma262.Runtime.DisposalAudit.Adapter

@[expose] public section

namespace Ecma262.Runtime.DisposalAudit
open AsyncFunctionAudit PromiseAudit PromiseAudit.States
open StackConstructors (title)
open StackConstructors.History (task_entry begin_iff)
open WeakConstructors (enter)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-- In contrast to a first disposal of a stack containing a nullish
entry, *every* repeated disposal returns a fresh already fulfilled
promise. The old registered resources, including pending asynchronous
ones, are not visited again. No new job or suspension is created. -/
theorem repeated {r caller : Realm} {opts : ScriptSyntax.Options} {i k j : Nat}
    {h : Heap} {o fn : ObjectId} {c : Cell} {s : DisposableSlots}
    (entry : WeakConstructors.Entry r h fn (.disposable true .dispose) (title true .dispose) 0 false)
    (found : h.objects o = some c) (brand : c.stackSlots true = some s)
    (closed : s.disposed = true) (promise : Installed r h i)
    (clear : RealmStages.Clear ⟨h,k⟩) (free : vacant h j) (args : List Value) :
    let cap := capAt k
    ∃ final, Runs (ecmaDispatch caller opts) h
      (call (.object fn) (.object o) args) final (.ok (.object cap.promise)) ∧
      h.objects cap.promise = none ∧ hasState final cap.promise (.fulfilled .undefined) ∧
      final.objects o = some c ∧ final.promiseJobs = h.promiseJobs ∧
      final.suspensions = h.suspensions ∧ final.nextSuspension = h.nextSuspension := by
  intro cap
  let frame := WeakConstructors.active r fn
  let first := enter h r fn
  let mid := States.finish r first k j
  let after := delivered r mid cap.promise ⟨j+1⟩ false .undefined
  have keep : Extends h first := ⟨fun _ _ x => x,fun _ _ x => x⟩
  obtain ⟨made,ex,live,pair,valid,_⟩ := factory (caller := caller) (opts := opts)
    (h := first) (k := k) (j := j) (keep.installed promise) clear free
  have retained : mid.objects o = some c := (keep.trans ex).1 _ _ found
  have fresh : h.objects cap.promise = none := clear ⟨k+1⟩ (by simp)
  have ne : o ≠ cap.promise := by rintro eq; rw [eq, fresh] at found; contradiction
  obtain ⟨settled,state,_,_,jobs⟩ :=
    settlement (caller := caller) (opts := opts) (cap := cap) pair live valid
      (.returned .undefined) (by intro _ _ bad; cases bad)
  have preserved := (delivered_at r mid cap.promise ⟨j+1⟩ false .undefined).2.2.1 o ne
  refine ⟨{after with contexts := h.contexts},?_,fresh,state,preserved.trans retained,jobs,rfl,rfl⟩
  apply StackConstructors.invoked entry (mode := true) (op := .dispose) (args := args)
    (recv := .object o) (final := after)
  apply StackConstructors.Async.start (ctx := frame) (cap := cap) made rfl
  let inside := {mid with contexts := frame :: mid.contexts}
  refine AsyncRun.finish (h' := inside) ?_ settled
  rw [task_entry]
  have empty : Runs (ecmaDispatch caller opts) inside
      (StackConstructors.History.beginDispose true o) inside (.ok none) := by
    apply (begin_iff (h := inside) retained brand).mpr
    rw [closed,ite_eq_left rfl]
    exact ⟨rfl,rfl⟩
  exact Runs.bind_normal empty.capture .done

end Ecma262.Runtime.DisposalAudit
