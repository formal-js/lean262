module

public import Ecma262.Runtime.PromiseHandlers.Reaction

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PromiseHandlers
open PromiseAudit PromiseAudit.States RealmStages ReferenceRecords HostLayer

set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {r caller : Realm} {h f : Heap} {opts : ScriptSyntax.Options}
    {fn o a : ObjectId} {v reason : Value} {c : Cell} {op : Builtin}
    {i j k : Nat} {s : PromiseState} {side w e b : Bool}
local notation "dispatch" => ecmaDispatch caller opts

def assimilated (r : Realm) (h : Heap) (k j : Nat) (o a : ObjectId) :=
  let made := finish r h k j
  let locked := store (entered r ⟨k+2⟩ made) ⟨j+1⟩ (.once none)
  let posted := Fields.posted locked (.thenable ⟨k+1⟩ o ⟨a,none⟩) (some r)
  {posted with contexts := h.contexts}

/-- Resolving a non-promise thenable through the captured intrinsic
constructor. Its then method is read now and invoked only by the
queued job. Both fresh resolving functions share the spent record. -/
theorem assimilate (live : Installed r h i) (atO : h.objects o = some c)
    (plain : c.flavor = .ordinary) (untyped : c.typedArray = none)
    (other : c.promise = none ∧ "PromiseState" ∉ c.undefinedSlots)
    (own : c.base.own (key "then") = some ⟨.data (.object a) w,e,b⟩)
    (code : Code r h a op) (clear : Clear ⟨h,k⟩) (free : vacant h j) :
    let resolved := assimilated r h k j o a
    Runs dispatch h (promiseResolve r r.promiseConstructor (.object o)) resolved (.ok ⟨k+1⟩) ∧
    Installed r resolved i ∧ resolved.objects ⟨k+1⟩ = some (initial r.promiseProto) ∧
    Clear ⟨resolved,k+4⟩ ∧ vacant resolved (j+2) ∧
    Spent resolved ⟨j+1⟩ ∧ Code r resolved a op ∧
    resolved.promiseJobs = h.promiseJobs ++
      [⟨.thenable ⟨k+1⟩ o ⟨a,none⟩,some r,getActiveScriptOrModule h.contexts⟩] := by
  intro resolved
  let made := finish r h k j
  let locked := store (entered r ⟨k+2⟩ made) ⟨j+1⟩ (.once none)
  let cb : JobCallback := ⟨a,none⟩
  let posted := Fields.posted locked (.thenable ⟨k+1⟩ o cb) (some r)
  obtain ⟨new,keep,pending,pair,available,more,next,jobs⟩ :=
    factory (caller := caller) (opts := opts) live clear free
  have seen : locked.objects o = some c := keep.1 _ _ atO
  have ne : o ≠ ⟨k+1⟩ := by
    intro eq
    rw [eq,show locked.objects ⟨k+1⟩ = some (initial r.promiseProto) from pending] at seen
    cases seen
    contradiction
  have read : TemplateAudit.Exact dispatch locked (get o (key "then")) locked (.object a) :=
    ProxyAudit.exact_data seen (by
      simp [ecmaDispatch,runtimeDispatch,plain,untyped,objectDispatch,ordinaryBody]) own _
  obtain ⟨d,found,flavor,owns,callable⟩ := (keep.thenCode code).live
  have owner : Runs dispatch locked (jobRealm r cb) locked (.ok r) := jobOwner found owns
  have go : Runs dispatch locked (resolvePromiseValue r ⟨k+1⟩ (.object o)) posted (.ok ()) := by
    change run _ _ _ _ _
    rw [run_resolution,resolveValue]
    simp only [Value.sameValue,decide_eq_true_eq,Value.object.injEq,ne,ite_false]
    refine ⟨locked,.ok (.object a),Conventions.method_iff.mp read.run,?_⟩
    refine .inl ⟨locked,true,positive.mpr ⟨rfl,_,rfl,d,found,callable⟩,?_⟩
    refine .inl ⟨locked,a,⟨rfl,rfl⟩,?_⟩
    exact .inl ⟨locked,cb,JobCallback.unchanged_make _ _ rfl,Fields.thenable owner⟩
  have sent : Runs dispatch made
      (call (.object (capAt k).resolve) .undefined [.object o]) resolved (.ok .undefined) :=
    attempt pair.resolve available _ _ _ go
  have madeLive := keep.installed live
  refine ⟨?_,⟨madeLive.ctor,madeLive.proto,madeLive.methods⟩,pending,more,?_,stored _ _ _,⟨d,found,flavor,owns,callable⟩,?_⟩
  · change run _ _ _ _ _
    rw [run_promise,promise]
    have no : slot Cell.hasPromiseState (.object o) h h (.ok false) :=
      .inl ⟨h,c,⟨_,atO,rfl,rfl⟩,rfl,by simp [Cell.hasPromiseState,other.1,other.2]⟩
    refine .inl ⟨h,false,no,?_⟩
    simp only [Bool.false_eq_true,ite_false,useCapability,←run_capability,←run_call]
    exact .inl ⟨made,capAt k,new,.inl ⟨resolved,_,sent,rfl,rfl⟩⟩
  · intro id high
    change (store (entered r ⟨k+2⟩ made) ⟨j+1⟩ (.once none)).promiseRecords id = _
    have diff : id ≠ ⟨j+1⟩ := by intro eq; rw [eq] at high; simp at high
    simp only [store,ite_eq_right diff]
    exact next id high
  · change made.promiseJobs ++ [_] = _
    rw [show made.promiseJobs = h.promiseJobs from jobs]
    rfl

private theorem idle_frame (live : Installed r h i)
    (pending : h.objects o = some (initial r.promiseProto))
    (code : Code r h a op) (clear : Clear ⟨h,k⟩) (free : vacant h j)
    (v : Value) (side : Bool) :
    let ready := close h r ⟨k⟩ (.thunk v side) 0
    let after := waiting r ready i (k+1) j (.pending [] []) o ⟨k⟩
    Code r after a op ∧ Clear ⟨after,k+5⟩ ∧ vacant after (j+2) := by
  intro ready after
  let inside := entered r ⟨i+11⟩ ready
  let base := finish r inside (k+1) j
  let updated := marked r (.pending [] []) (capAt (k+1)) ⟨k⟩
  have keep : Extends h ready :=
    Extends.closure (clear ⟨k⟩ (Nat.le_refl _)) r (.thunk v side) 0
  have enter : Extends ready inside := ⟨fun _ _ eq => eq,fun _ _ eq => eq⟩
  have space : Clear ⟨inside,k+1⟩ := clear.advance r (.promiseClosure (.thunk v side)) 0 JSString.empty
  have insideLive := enter.installed (keep.installed live)
  obtain ⟨_,extend,_,_,_,space',free',_⟩ :=
    factory (caller := r) (opts := {}) (j := j) insideLive space free
  have still : Code r base a op := (keep.trans (enter.trans extend)).thenCode code
  have diff : a ≠ o := away (s := .pending [] []) code pending
  refine ⟨preserve still (Heap.get_other base o a updated diff),?_,free'⟩
  intro q high
  have ne : q ≠ o := by
    rintro rfl
    have empty := clear q (show k ≤ q.id by change k+5 ≤ q.id at high; omega)
    rw [pending] at empty
    contradiction
  exact (Heap.get_other base o q updated ne).trans (space' q high)

/-- The complete cleanup body when the callback returns a thenable.
The restoring thunk waits on the fresh intrinsic promise. It is
registered before the thenable job runs. -/
theorem cleanup_thenable (live : Installed r h i) (atO : h.objects o = some c)
    (plain : c.flavor = .ordinary) (untyped : c.typedArray = none)
    (other : c.promise = none ∧ "PromiseState" ∉ c.undefinedSlots)
    (own : c.base.own (key "then") = some ⟨.data (.object a) w,e,b⟩)
    (code : Code r h a op) (clear : Clear ⟨h,k⟩) (free : vacant h j)
    (thunk : Code r h fn (.promiseClosure (.thunk (.object o) false)))
    (v : Value) (side : Bool) :
    ∃ last, Runs dispatch h (promiseFinally r r.promiseConstructor fn side v)
        last (.ok (.object (capAt (k+5)).promise)) ∧
      last.promiseJobs = h.promiseJobs ++
        [⟨.thenable ⟨k+1⟩ o ⟨a,none⟩,some r,getActiveScriptOrModule h.contexts⟩] ∧
      last.contexts = h.contexts ∧ Code r last a op ∧
      Clear ⟨last,k+9⟩ ∧ vacant last (j+4) ∧
      Waiting r (assimilated r h k j o a) last (.pending [] []) ⟨k+1⟩ ⟨k+4⟩ v side (k+5) (j+2) := by
  let mid := assimilated r h k j o a
  have returned : Runs dispatch h (call (.object fn) .undefined []) h (.ok (.object o)) :=
    (restore_call thunk).mpr ⟨rfl,rfl⟩
  obtain ⟨resolve,installed,pending,more,next,_,liveThen,posted⟩ :=
    assimilate (caller := caller) (opts := opts) live atO plain untyped other own code clear free
  obtain ⟨go,info⟩ := continue_with (caller := caller) (opts := opts)
    (s := .pending [] []) installed pending more next v side
  obtain ⟨still,room,free'⟩ := idle_frame installed pending liveThen more next v side
  let ready := close mid r ⟨k+4⟩ (.thunk v side) 0
  let last := waiting r ready i (k+5) (j+2) (.pending [] []) ⟨k+1⟩ ⟨k+4⟩
  refine ⟨last,cleanup_iff.mpr (.inr ⟨h,_,returned,.inr ⟨mid,_,⟨k+4⟩,resolve,
      more _ (Nat.le_refl _),go⟩⟩),?_,rfl,still,room,free',info⟩
  exact (info.reaction.pending.mp ⟨_,_,rfl⟩).trans posted

end Ecma262.Runtime.PromiseHandlers
