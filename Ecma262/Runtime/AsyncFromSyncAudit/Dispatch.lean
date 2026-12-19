module

public import Ecma262.Runtime.AsyncFromSyncAudit.Methods
public import Ecma262.Runtime.PromiseAudit.States.Delivery

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AsyncFromSyncAudit
open ReferenceRecords PromiseAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {h mid f : Heap} {r caller : Realm} {obj fn : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {op : Op}
    {args : List Value} {value : Value} {c : Cell} {it : IteratorRecord}

/-- The asserted slot is checked before the capability is created. The
record used for the operation is read from the post-capability heap. -/
theorem inner (op : Op) (obj : ObjectId) (args : List Value) :
    Runs δ h (asyncIterator r op.method (.object obj) args) f (.ok value) ↔
    ∃ first before mid cap after it, h.objects obj = some first ∧ first.syncIterator = some before ∧
      Runs δ h (newPromiseCapability r (.object r.promiseConstructor)) mid (.ok cap) ∧
      mid.objects obj = some after ∧ after.syncIterator = some it ∧
      Runs δ mid (op.body r obj cap it args.head?) f (.ok value) := by
  have eq : asyncIterator r op.method (.object obj) args =
      AsyncFn.withSync r (.object obj) (fun o cap it => op.body r o cap it args.head?) := by
    cases op <;> rfl
  rw [eq]
  simp only [AsyncFn.withSync,Bind.bind,Ecma262.Runtime.HostLayer.Rejections.read_then]
  constructor
  · rintro ⟨a,found,rest⟩
    cases first : a.syncIterator with
    | none =>
      rw [first] at rest
      exact False.elim (EnvironmentRecords.no_required rest)
    | some before =>
      rw [first] at rest
      rcases Conventions.question_iff.mp rest with ⟨mid,cap,made,tail⟩|⟨_,_,bad⟩
      · obtain ⟨b,live,more⟩ := Ecma262.Runtime.HostLayer.Rejections.read_then.mp tail
        obtain ⟨it,slot,body⟩ := EnvironmentRecords.required_iff.mp more
        exact ⟨_,_,_,_,_,_,found,first,made,live,slot,body⟩
      · contradiction
  · rintro ⟨a,before,mid,cap,after,it,found,first,made,live,slot,body⟩
    refine ⟨_,found,?_⟩
    rw [first]
    apply Runs.bind_normal made
    exact Ecma262.Runtime.HostLayer.Rejections.read_then.mpr ⟨_,live,EnvironmentRecords.required_iff.mpr ⟨_,slot,body⟩⟩

/-- Observable public-call equivalence for any normal return, including
methods returning a rejected Promise. The effect includes the exact
behavior for all abrupt child computations. -/
theorem public_iff (method : Code r h fn (.asyncIterator op.method)) (obj : ObjectId)
    (args : List Value) :
    let δ := ecmaDispatch caller opts host policy
    Runs δ h (call (.object fn) (.object obj) args) f (.ok value) ↔
    ∃ first before mid cap after it last, h.objects obj = some first ∧ first.syncIterator = some before ∧
      capability δ r (.object r.promiseConstructor) (entered r fn h) mid (.ok cap) ∧
      mid.objects obj = some after ∧ after.syncIterator = some it ∧
      op.effect δ r obj cap it args.head? mid last (.ok value) ∧ f = {last with contexts := h.contexts} := by
  intro δ
  rw [method.call_iff,States.active_normal]
  change (∃ last, Runs δ (entered r fn h) (asyncIterator r op.method (.object obj) args)
    last (.ok value) ∧ _) ↔ _
  simp only [inner,←run_body,←run_capability,run]
  constructor
  · rintro ⟨last,⟨a,b,m,k,z,t,w,x,y,u,v,q⟩,eq⟩
    exact ⟨a,b,m,k,z,t,last,w,x,y,u,v,q,eq⟩
  · rintro ⟨a,b,m,k,z,t,last,w,x,y,u,v,q,eq⟩
    exact ⟨last,⟨a,b,m,k,z,t,w,x,y,u,v,q⟩,eq⟩

/-- A constructive entry rule with the real intrinsic capability and
fresh executor, two resolving functions, promise and once-only record. -/
theorem via_builtin (method : Code r h fn (.asyncIterator op.method)) (live : h.objects obj = some c)
    (slot : c.syncIterator = some it) {i k j : Nat} (proto : Installed r h i)
    (clear : RealmStages.Clear ⟨h,k⟩) (free : States.vacant h j) (args : List Value)
    (body : Runs (ecmaDispatch caller opts) (States.finish r (entered r fn h) k j)
      (op.body r obj (States.capAt k) it args.head?) f (.ok value)) :
    Runs (ecmaDispatch caller opts) h (call (.object fn) (.object obj) args)
      {f with contexts := h.contexts} (.ok value) := by
  have ext : States.Extends h (entered r fn h) := ⟨fun _ _ a => a,fun _ _ a => a⟩
  obtain ⟨made,kept,_⟩ := States.factory (caller := caller) (opts := opts) (ext.installed proto)
    (k := k) (j := j) clear free
  apply (method.call_iff _ _).mpr
  apply States.active_normal.mpr
  exact ⟨f,(inner op obj args).mpr ⟨_,_,_,_,_,_,live,slot,made,kept.1 _ _ live,slot,body⟩,rfl⟩

end Ecma262.Runtime.AsyncFromSyncAudit
