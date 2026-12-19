import Ecma262.Runtime.AsyncFromSyncAudit

namespace Checks.AsyncFromSyncAudit
open Ecma262 Runtime Runtime.AsyncFromSyncAudit Runtime.PromiseAudit.States
open Runtime.RealmLayout (realm Policies)
open Runtime.RealmStages (Clear stageDispatch)
open Runtime.Enumeration (hasDone)
set_option maxRecDepth 8192
set_option maxHeartbeats 2900000

/-- A small heap containing the intrinsic Promise table at its actual
layout addresses. The synchronous next borrows the async identity
method and returns a result whose value is a settled promise. -/
private def initial (r : Realm) (reject : Bool) (v : Value) : Heap where
  envs := fun _ => none
  objects := fun o =>
    if o.id < 1100 then
      match o.id with
      | 49 => some (PromiseAudit.linked r 1000)
      | 79 => some (PromiseAudit.inherited r 1000)
      | 116 => some bare
      | 301 => some (hasDone r (.object ⟨302⟩) false)
      | 302 => some (plain r (outcome reject v))
      | 303 => some (builtinCell r (.asyncIterator .identity) (some r.functionProto))
      | 304 => some bare
      | _ => (PromiseAudit.functions 1000).find? (fun entry => entry.1 = o.id) |>.map
        (fun (_,name,n,code) => StandardObjects.builtFunction r code r.functionProto n name name)
    else none

private theorem promises (p : Policies) (reject : Bool) (v : Value) :
    PromiseAudit.Installed (realm p) (initial (realm p) reject v) 1000 := by
  refine ⟨rfl,rfl,?_⟩
  intro j name n op mem
  simp only [PromiseAudit.functions,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with a|a|a|a|a|a|a|a|a|a|a|a <;> cases a <;> rfl

private theorem start (p : Policies) (reject : Bool) (v : Value) (it : IteratorRecord) :
    let r := realm p
    let h := initial r reject v
    ∃ mid f,
      Runs (stageDispatch r) h (complete r) mid (.ok ()) ∧
      Runs (ecmaDispatch r) mid (createAsyncFromSyncIterator r it) f (.ok ⟨⟨1103⟩,.object ⟨1100⟩,false⟩) ∧
      Installed r f 1100 ∧ PromiseAudit.Installed r f 1000 ∧ f.objects ⟨1103⟩ = some (wrapper r it) ∧
      Extends h f ∧ Clear ⟨f,1104⟩ ∧ vacant f 0 ∧ f.contexts = [] ∧ f.promiseJobs = [] := by
  intro r h
  have clear : Clear ⟨h,1100⟩ := by
    intro z high
    simp only [h,initial,ite_eq_right (Nat.not_lt.mpr high)]
  obtain ⟨mid,ran,table,ext,room,records,idle,quiet⟩ :=
    install r (h := h) (n := 1100) rfl (show 6 < 1100 by decide) clear
  have free := room ⟨1103⟩ (Nat.le_refl _)
  obtain ⟨made,still,seen⟩ := create (caller := r) (opts := {}) (host := {}) (policy := none)
    table free it
  have keep := ext.trans (Extends.add free (wrapper r it))
  refine ⟨mid,_,ran,made,still,keep.installed (promises p reject v),seen,keep,?_,?_,idle,quiet⟩
  · intro z high
    change 1104 ≤ z.id at high
    have diff : z ≠ ⟨1103⟩ := by intro eq;subst z;exact Nat.not_succ_le_self _ high
    exact (mid.get_other _ _ _ diff).trans (room z (show 1103 ≤ z.id by omega))
  · intro id _
    change mid.promiseRecords id = none
    rw [records];rfl

theorem next_job (p : Policies) (reject : Bool) (v : Value) (args : List Value)
    (owner : ScriptOrModule → Realm) :
    let r := realm p
    let δ := ecmaDispatch r
    let it := source ⟨301⟩ ⟨303⟩
    ∃ mid f queued settled,
      Runs (stageDispatch r) (initial r reject v) (complete r) mid (.ok ()) ∧
      Runs δ mid (createAsyncFromSyncIterator r it) f (.ok ⟨⟨1103⟩,.object ⟨1100⟩,false⟩) ∧
      Runs δ f (call (.object ⟨1100⟩) (.object ⟨1103⟩) args) queued (.ok (.object ⟨1105⟩)) ∧
      queued.objects ⟨1105⟩ = some (PromiseAudit.initial r.promiseProto) ∧
      queued.promiseJobs = [job r 1104 reject v] ∧
      RunPromiseJob δ owner r queued (job r 1104 reject v) settled ∧
      settled.objects ⟨1105⟩ =
        some (plain r (if reject then .rejected v else .fulfilled (.object ⟨1110⟩))) ∧
      (reject = false → settled.objects ⟨1110⟩ = some (hasDone r v false)) ∧
      settled.promiseJobs = [] := by
  intro r δ it
  obtain ⟨mid,f,install,create,table,proto,seen,kept,clear,free,idle,quiet⟩ := start p reject v it
  have identity : PromiseAudit.Code r (initial r reject v) ⟨303⟩ (.asyncIterator .identity) :=
    ⟨builtinCell r (.asyncIterator .identity) (some r.functionProto),rfl,rfl,rfl,rfl⟩
  obtain ⟨queued,call,info⟩ := launch (caller := r) (opts := {}) (src := ⟨302⟩)
    (reject := reject) (v := v) (obj := ⟨301⟩) (identity := ⟨303⟩) (table.code .next)
    seen (kept.thenCode identity) (kept.1 _ _ rfl) (kept.1 _ _ rfl) (kept.1 _ _ rfl)
    proto clear free idle quiet args
  obtain ⟨last,run,done,body,_,empty,_⟩ := info.complete (caller := r) (opts := {}) owner
  exact ⟨mid,f,queued,last,install,create,call,info.pending.pending,info.queue,run,done,body,empty⟩

/-- Three independent calls from the same freshly created adaptor.
The missing synchronous methods have three different consequences. -/
theorem missing (p : Policies) (args : List Value) :
    let r := realm p
    let δ := ecmaDispatch r
    let it : IteratorRecord := ⟨⟨304⟩,.undefined,false⟩
    let error := some (plain r (.rejected (.object ⟨1108⟩)))
    ∃ h next ret thr,
      Runs δ h (call (.object ⟨1100⟩) (.object ⟨1103⟩) args) next (.ok (.object ⟨1105⟩)) ∧
      next.objects ⟨1105⟩ = error ∧ next.objects ⟨1103⟩ = some (wrapper r it.finish) ∧
      Runs δ h (call (.object ⟨1101⟩) (.object ⟨1103⟩) args) ret (.ok (.object ⟨1105⟩)) ∧
      ret.objects ⟨1105⟩ = some (plain r (.fulfilled (.object ⟨1108⟩))) ∧
      ret.objects ⟨1108⟩ = some (hasDone r (args.head?.getD .undefined) true) ∧
      Runs δ h (call (.object ⟨1102⟩) (.object ⟨1103⟩) args) thr (.ok (.object ⟨1105⟩)) ∧
      thr.objects ⟨1105⟩ = error ∧ thr.objects ⟨1103⟩ = some (wrapper r it) ∧
      thr.objects ⟨1108⟩ = some (errorCell (r.errorProto (.native .typeError))) := by
  intro r δ it error
  obtain ⟨_,h,_,_,table,proto,seen,kept,clear,free,_,_⟩ := start p false .undefined it
  have sourceAt : h.objects it.iterator = some bare := kept.1 _ _ rfl
  have noThen : NoThen r h := ⟨bare,kept.1 _ _ rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨next,callNext,bad,_,finished,_⟩ := missing_next (caller := r) (opts := {})
    (table.code .next) seen rfl proto clear free args
  obtain ⟨ret,callRet,fulfilled,result,_⟩ := public_return (caller := r) (opts := {})
    (table.code .stop) seen sourceAt noThen proto clear free args
  obtain ⟨thr,callThr,refused,newError,unchanged,_⟩ := public_throw (caller := r) (opts := {})
    (table.code .interrupt) seen sourceAt proto clear free args
  exact ⟨h,next,ret,thr,callNext,bad,finished,callRet,fulfilled,result,callThr,refused,unchanged,newError⟩

end Checks.AsyncFromSyncAudit
