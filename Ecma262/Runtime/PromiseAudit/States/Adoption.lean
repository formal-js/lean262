module

public import Ecma262.Runtime.PromiseAudit.States.Control

@[expose] public section

namespace Ecma262.Runtime.PromiseAudit.States
open HostLayer ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {δ : Dispatch} {h f : Heap} {r caller : Realm} {o other fn yes no : ObjectId}
    {id : RecordId} {opts : ScriptSyntax.Options} {i : Nat}

def hasState (h : Heap) (o : ObjectId) (s : PromiseState) :=
  ∃ c flag, h.objects o = some c ∧ c.promise = some ⟨s,flag⟩

/-- Witness for the handoff, including the actual Get and the captured
then action. The original pair has been consumed by the time of that Get.
The referenced object may be an arbitrary thenable. -/
structure Handoff (δ : Dispatch) (r : Realm) (id : RecordId) (o other yes : ObjectId)
    (cb : JobCallback) (h f : Heap) : Prop where
  available : Available h id o
  distinct : other ≠ o
  lookup : ∃ mid, Thenable δ other (store (entered r yes h) id (.once none)) mid cb.callback
  invoked : Runs δ h (call (.object yes) .undefined [.object other]) f (.ok .undefined)
  consumed : Spent f id
  queued : ∃ owner origin, (⟨.thenable o other cb,owner,origin⟩ : ScheduledPromiseJob) ∈ f.promiseJobs

/-- Original capability at a completed operation boundary. Resolution is
tracked relative to its original functions. A thenable job can create
a fresh pair afterwards. A merely cleared record during a reentrant Get
is insufficient evidence of a completed handoff. -/
inductive Status (δ : Dispatch) (r : Realm) (h : Heap) (id : RecordId)
    (o yes : ObjectId) (s : PromiseState) : Prop
  | openPair (pending : Pending s) (available : Available h id o)
  | adopting (pending : Pending s) (spent : Spent h id)
      (transfer : ∃ other cb before after, Handoff δ r id o other yes cb before after)
  | settled (done : Settled s) (spent : Spent h id)

def Locked (h : Heap) (id : RecordId) (s : PromiseState) := Pending s ∧ Spent h id
def Resolved (h : Heap) (id : RecordId) (s : PromiseState) := Settled s ∨ Locked h id s
def Unresolved (h : Heap) (id : RecordId) (s : PromiseState) := ¬ Resolved h id s

theorem unresolved_pending {s : PromiseState} (openPair : Unresolved h id s) : Pending s := by
  cases s <;> simp_all [Pending,Unresolved,Resolved,Settled]

theorem Status.meaning {s : PromiseState} (status : Status δ r h id o yes s) :
    (Resolved h id s ↔ Spent h id) ∧ (Unresolved h id s ↔ Available h id o) ∧
    (Locked h id s → ∃ other cb before after, Handoff δ r id o other yes cb before after) := by
  cases status with
  | openPair pending available =>
    have n : ¬ Spent h id := fun spent => unavailable spent available
    simp [Resolved,Locked,Unresolved,Settled,pending,n,available]
  | adopting pending spent event =>
    have n := unavailable (o := o) spent
    simp [Resolved,Locked,Unresolved,Settled,pending,spent,n,event]
  | settled done spent =>
    have n := unavailable (o := o) spent
    have neg : ¬ Pending s := done
    simp [Resolved,Locked,Unresolved,neg,done,spent,n]

theorem Status.inert {s : PromiseState} (status : Status δ r h id o yes s)
    (resolved : Resolved h id s) (pair : Pair r h id yes no)
    (caller : Realm) (opts : ScriptSyntax.Options) (host : Host) (policy : Option Sort.Policy)
    (recv : Value) (args : List Value) (out : Outcome Value) (f : Heap) :
    (Runs (ecmaDispatch caller opts host policy) h (call (.object yes) recv args) f out ↔
      f = h ∧ out = .ok .undefined) ∧
    (Runs (ecmaDispatch caller opts host policy) h (call (.object no) recv args) f out ↔
      f = h ∧ out = .ok .undefined) :=
  ⟨spent_iff pair.resolve (status.meaning.1.mp resolved) recv args,
    spent_iff pair.reject (status.meaning.1.mp resolved) recv args⟩

theorem original_status {executor : ObjectId} {pid : RecordId}
    (created : Generated r h executor o yes no pid id) :
    Pair r h id yes no ∧ hasState h o (.pending [] []) ∧
    Status δ r h id o yes (.pending [] []) ∧ Unresolved h id (.pending [] []) := by
  have fresh : Status δ r h id o yes (.pending [] []) :=
    .openPair ⟨_,_,rfl⟩ created.promiseOrEmpty
  exact ⟨(original created).1,⟨_,false,created.pending,rfl⟩,fresh,
    fresh.meaning.2.1.mpr created.promiseOrEmpty⟩

theorem inherited_then (live : Installed r h i)
    (cell : h.objects other = some (initial r.promiseProto)) :
    Thenable (ecmaDispatch caller opts) other h h ⟨i+11⟩ := by
  let k := key "then"
  refine ⟨?_,_,live.methods _ _ _ _ (.head _),rfl⟩
  refine .step (.invoke cell (body := ordinaryGet other k (.object other)) rfl ?_) .done
  refine .step (.invoke cell (body := .done none) rfl .done) ?_
  refine .step (.invoke cell (body := .done (some r.promiseProto)) rfl .done) ?_
  refine .step (.invoke live.proto (body := ordinaryGet r.promiseProto k (.object other)) rfl ?_) .done
  exact .step (.invoke live.proto (body := .done ((inherited r i).base.own k)) rfl .done) .done

theorem jobOwner {c : Cell} (live : h.objects fn = some c) (owner : c.realm = some r) :
    Runs δ h (jobRealm r ⟨fn,none⟩) h (.ok r) :=
  Runs.bind_normal (CollectionInstances.realm_of r r live owner).capture .done

def adopting (r : Realm) (id : RecordId) (o other yes : ObjectId) (i : Nat) (h : Heap) :=
  let pre := store (entered r yes h) id (.once none)
  let after := Fields.posted pre (.thenable o other ⟨⟨i+11⟩,none⟩) (some r)
  {after with contexts := h.contexts}

/-- Resolution of one pending promise with another by its ordinary
inherited then. No callback evaluation, settlement, or host scheduling
assumption is used. The host's default callback operation is executable
in either browser mode. -/
theorem adopt (live : Installed r h i) (pair : Pair r h id yes no) (valid : Available h id o)
    (pending : h.objects o = some (initial r.promiseProto))
    (also : h.objects other = some (initial r.promiseProto)) (different : other ≠ o) :
    let f := adopting r id o other yes i h
    let cb : JobCallback := ⟨⟨i+11⟩,none⟩
    Handoff (ecmaDispatch caller opts) r id o other yes cb h f ∧
      added h f = [.thenable o other cb] ∧
      hasState f o (.pending [] []) ∧ hasState f other (.pending [] []) ∧
      Pair r f id yes no ∧ Status (ecmaDispatch caller opts) r f id o yes (.pending [] []) ∧
      Locked f id (.pending [] []) ∧ Resolved f id (.pending [] []) := by
  intro f cb
  let δ := ecmaDispatch caller opts
  let pre := store (entered r yes h) id (.once none)
  let after := Fields.posted pre (.thenable o other cb) (some r)
  have same : Installed r pre i := ⟨live.ctor,live.proto,live.methods⟩
  have read := inherited_then (caller := caller) (opts := opts) (other := other) same also
  have fn := same.methods _ _ _ _ (.head _)
  have realm : Runs δ pre (jobRealm r cb) pre (.ok r) := jobOwner fn rfl
  have resolve : Runs δ pre (resolvePromiseValue r o (.object other)) after (.ok ()) := by
    change run _ _ _ _ _
    rw [run_resolution,resolveValue]
    simp only [Value.sameValue,decide_eq_true_eq,Value.object.injEq,different,ite_false]
    refine ⟨pre,.ok (.object ⟨i+11⟩),Conventions.method_iff.mp read.1,?_⟩
    refine .inl ⟨pre,true,positive.mpr ⟨rfl,_,rfl,read.2⟩,?_⟩
    refine .inl ⟨pre,⟨i+11⟩,⟨rfl,rfl⟩,?_⟩
    exact .inl ⟨pre,cb,JobCallback.unchanged_make _ _ rfl,Fields.thenable realm⟩
  have spent : Spent f id := stored _ _ _
  have transfer : Handoff δ r id o other yes cb h f := by
    refine ⟨valid,different,⟨_,read⟩,attempt pair.resolve valid _ _ _ resolve,spent,some r,getActiveScriptOrModule pre.contexts,?_⟩
    exact List.mem_append_right _ (.head _)
  have state : Status δ r f id o yes (.pending [] []) :=
    .adopting ⟨_,_,rfl⟩ spent ⟨_,_,_,_,transfer⟩
  refine ⟨transfer,?_,⟨_,false,pending,rfl⟩,⟨_,false,also,rfl⟩,same_code (h := h) (fun _ _ e => e) pair,
    state,⟨⟨_,_,rfl⟩,spent⟩,state.meaning.1.mpr spent⟩
  simp [added,f,adopting,Fields.posted,store,entered,cb]

end Ecma262.Runtime.PromiseAudit.States
