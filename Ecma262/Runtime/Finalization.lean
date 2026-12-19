module

public import Ecma262.Runtime.Finalization.Failure
public import Ecma262.Runtime.FunctionPrototype
public import Ecma262.Runtime.RealmStages.Allocation

@[expose] public section

namespace Ecma262.Runtime.Finalization.Reentry
open WeakConstructors (Entry enter unregister_iff)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h f : Heap} {o invokeFn unregister cb held : ObjectId}

open RealmStages (stageDispatch)
open JobSchedule (RunJob)

def hostJobs (r : Realm) : JobSchedule.Environment where
  dispatch := fun _ => stageDispatch r
  initial := fun _ => r
  prepare := fun _ _ => .done ()
  cleanup := fun _ _ => .done ()

def queued (h : Heap) (o : ObjectId) : Heap :=
  {h with contexts := [],cleanupJobs := o :: h.cleanupJobs}

theorem selected (run : Runs (stageDispatch r) h (finalizationJob o) f (.ok ()))
    (entry : h.contexts = []) (exit : f.contexts = []) :
    RunJob (hostJobs r) r.agentSignifier (queued h o) (.cleanup o) f := by
  refine ⟨h,f,scheduled.mpr ⟨⟨rfl,rfl⟩,rfl,⟨0,rfl,?_⟩,?_,job_iff.mp run,.done,exit⟩⟩
  · have same : dequeue (queued h o) 0 = h := by
      change {h with contexts := [],cleanupJobs := h.cleanupJobs} = h
      rw [← entry]
    rw [same]
    exact .done
  · exact ⟨by simp [JobSchedule.Job.realm],by simp [entry],trivial⟩

/-- Three independent executions from one and the same pending job.
Removing its queue entry does not oblige it to select any cell. -/
theorem alternatives {err : ObjectId} (links : Links r h o invokeFn unregister cb held)
    (mode : r.browser = false) (idle : h.contexts = [])
    (found : h.objects o = some (registry r cb [first held,second o]))
    (space : h.objects err = none) :
    let runs := RunJob (hostJobs r) r.agentSignifier (queued h o) (.cleanup o)
    let bad := failed h r o cb held err
    runs h ∧ runs (emptied h r o cb) ∧ runs (report bad (.object err)) ∧
    (emptied h r o cb).objects o = some (registry r cb []) ∧
    bad.objects o = some (registry r cb [first held]) ∧
    bad.objects err = some (typeError r) ∧
    (report bad (.object err)).cleanupErrors = h.cleanupErrors ++ [.object err] := by
  obtain ⟨_,go,result,_⟩ := reenter (initial := r) (opts := {})
    (host := {agentSignifier := r.agentSignifier}) (policy := some StableSort.policy)
    links mode found
  obtain ⟨_,fail,kept,error,errors⟩ := reversed (initial := r) (opts := {})
    (host := {agentSignifier := r.agentSignifier}) (policy := some StableSort.policy)
    links mode found space
  exact ⟨selected (r := r) (skipped found) idle idle,selected go idle idle,
    selected fail idle idle,result,kept,error,errors⟩

def setup (r : Realm) (h : Heap) (n : Nat) (fn method : ObjectId) :=
  let reg : ObjectId := ⟨n⟩
  let cb : ObjectId := ⟨n+1⟩
  let held : ObjectId := ⟨n+2⟩
  let idle : Heap := {h with contexts := []}
  let callback := idle.set cb (bound r fn (.object fn) [])
  let functions := callback.set held (bound r method (.object reg) [.object reg])
  functions.set reg (registry r cb [first held,second reg])

theorem setup_links {n : Nat} (methods : FunctionPrototype.Installed r h)
    (weak : WeakConstructors.Installed r h)
    (space : ∀ j ≥ n, h.objects ⟨j⟩ = none) :
    ∃ fn method,
      let ready := setup r h n fn method
      Links r ready ⟨n⟩ fn method ⟨n+1⟩ ⟨n+2⟩ ∧
        ready.objects ⟨n+3⟩ = none := by
  obtain ⟨fn,_,called⟩ := methods.methods .call
  obtain ⟨method,_,remove⟩ := ((weak .registry).methods
    (lit "unregister",1,.unregister) (by decide +kernel)).linked
  refine ⟨fn,method,?_⟩
  intro ready
  have same (i : ObjectId) (a : i ≠ ⟨n⟩) (b : i ≠ ⟨n+1⟩) (c : i ≠ ⟨n+2⟩) :
      ready.objects i = h.objects i := by
    simp only [ready,setup,Heap.get_other _ _ _ _ a,Heap.get_other _ _ _ _ c,
      Heap.get_other _ _ _ _ b]
  have entry {id op label arity} (base : WeakConstructors.Entry r h id op label arity false) :
      WeakConstructors.Entry r ready id op label arity false :=
    base.after (same _ (base.fresh_ne (space n (by omega)))
      (base.fresh_ne (space (n+1) (by omega))) (base.fresh_ne (space (n+2) (by omega))))
  refine ⟨⟨entry called,entry remove,?_,?_⟩,?_⟩
  · simp [ready,setup,Heap.set]
  · simp [ready,setup,Heap.set]
  · rw [same _ (by simp) (by simp) (by simp)]
    exact space _ (by omega)

end Ecma262.Runtime.Finalization.Reentry
