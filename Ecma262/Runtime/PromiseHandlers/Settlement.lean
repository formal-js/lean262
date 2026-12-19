module

public import Ecma262.Runtime.PromiseHandlers.Reaction

@[expose] public section

namespace Ecma262.Runtime.PromiseHandlers
open PromiseAudit PromiseAudit.States RealmStages

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {r caller : Realm} {h f : Heap} {opts : ScriptSyntax.Options}
    {fn o a : ObjectId} {v reason : Value} {ctor : ObjectId}
    {i j k : Nat} {side failed : Bool}

local notation "dispatch" => ecmaDispatch caller opts

/-- A throwing cleanup replaces either kind of original completion,
before any PromiseResolve, property access or thunk allocation. -/
theorem thrown (handler : Code r h a (.promiseClosure (.finallyDo ctor fn side)))
    (throws : Code r h fn (.promiseClosure (.thunk reason true)))
    (recv : Value) (args : List Value) :
    Runs dispatch h (call (.object a) recv args) h (.error (.thrown reason)) := by
  let inner := entered r a h
  have keep : Extends h inner := ⟨fun _ _ eq => eq,fun _ _ eq => eq⟩
  have called : Runs dispatch inner (call (.object fn) .undefined []) inner
      (.error (.thrown reason)) :=
    (restore_call (keep.thenCode throws)).mpr ⟨rfl,rfl⟩
  refine (cleanup_call handler).mpr ⟨inner,inner,.thrown reason,?_,⟨rfl,rfl⟩,rfl⟩
  rw [←cleanup_body]
  exact cleanup_iff.mpr (.inl ⟨_,called,rfl⟩)

def outcomeJob (r : Realm) (k : Nat) (failed : Bool) (x : Value) : ScheduledPromiseJob :=
  ⟨resumeJob (capAt (k+1)) ⟨k⟩ failed x,if failed then none else some r,none⟩

/-- Call the actual one-argument closure with a callback returning an
already settled intrinsic promise. The continuation is a new promise.
Execute its only queued reaction under the host's oldest-job transition.
Arbitrary reasons and non-object fulfilled values settle directly. -/
theorem settle_cleanup
    (handler : Code r h a (.promiseClosure (.finallyDo r.promiseConstructor fn side)))
    (returns : Code r h fn (.promiseClosure (.thunk (.object o) false)))
    (live : Installed r h i) (cell : h.objects o = some (plain r (outcome failed x)))
    (clear : Clear ⟨h,k⟩) (free : vacant h j)
    (idle : h.contexts = []) (quiet : h.promiseJobs = [])
    (direct : Direct (failedSide side failed) (payload v failed x))
    (owner : ScriptOrModule → Realm) (recv : Value) (tail : List Value) :
    ∃ after last,
      Runs dispatch h (call (.object a) recv (v::tail)) after
        (.ok (.object (capAt (k+1)).promise)) ∧
      Waiting r h after (outcome failed x) o ⟨k⟩ v side (k+1) j ∧
      after.promiseJobs = [outcomeJob r k failed x] ∧
      RunPromiseJob dispatch owner r after (outcomeJob r k failed x) last ∧
      hasState last (capAt (k+1)).promise (outcome (failedSide side failed) (payload v failed x)) ∧
      Spent last ⟨j+1⟩ ∧ last.promiseJobs = [] := by
  let inner := entered r a h
  let ready := close inner r ⟨k⟩ (.thunk v side) 0
  let last := waiting r ready i (k+1) j (outcome failed x) o ⟨k⟩
  let after := {last with contexts := h.contexts}
  have keep : Extends h inner := ⟨fun _ _ eq => eq,fun _ _ eq => eq⟩
  have called : Runs dispatch inner (call (.object fn) .undefined []) inner (.ok (.object o)) :=
    (restore_call (keep.thenCode returns)).mpr ⟨rfl,rfl⟩
  have same := keep.installed live
  have use := identity_resolve (caller := caller) (opts := opts) same (keep.1 _ _ cell)
  obtain ⟨go,obs,mark,code,pending,pair,valid⟩ := continue_with (caller := caller) (opts := opts)
    (k := k) (j := j) same (keep.1 _ _ cell) clear free v side
  have ran : Runs dispatch inner (promiseFinally r r.promiseConstructor fn side v) last
      (.ok (.object (capAt (k+1)).promise)) :=
    cleanup_iff.mpr (.inr ⟨inner,_,called,.inr ⟨inner,o,⟨k⟩,use,clear _ (Nat.le_refl _),go⟩⟩)
  have exit : Extends last after := ⟨fun _ _ eq => eq,fun _ _ eq => eq⟩
  have wait : Waiting r h after (outcome failed x) o ⟨k⟩ v side (k+1) j :=
    ⟨⟨obs.prefixKept,obs.fulfilled,obs.rejected,obs.pending,obs.settled⟩,
      mark,exit.thenCode code,pending,⟨exit.thenCode pair.resolve,exit.thenCode pair.reject⟩,valid⟩
  have queue : after.promiseJobs = [outcomeJob r k failed x] := by
    cases failed <;>
      change h.promiseJobs ++ [⟨_,_,getActiveScriptOrModule
        (context r ⟨i+11⟩ :: context r a :: h.contexts)⟩] = _ <;>
      rw [quiet,idle] <;> rfl
  obtain ⟨finish,job,state,spent,empty⟩ :=
    wait.oldest (caller := caller) (opts := opts) failed x direct idle owner queue
  refine ⟨after,finish,(handler.call_iff _ _).mpr ?_,wait,queue,job,state,spent,empty⟩
  exact active_normal.mpr ⟨last,ran,rfl⟩

end Ecma262.Runtime.PromiseHandlers
