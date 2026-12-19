module

public import Ecma262.Runtime.PromiseAudit.States.Then

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PromiseAudit.States
open HostLayer RealmStages

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {h f : Heap} {r caller : Realm} {o other yes no : ObjectId} {id : RecordId}
    {opts : ScriptSyntax.Options} {i k j : Nat}

def relayState (k : Nat) :=
  PromiseState.pending [⟨some (capAt (k+2)),false,some ⟨⟨k⟩,none⟩⟩]
    [⟨some (capAt (k+2)),true,some ⟨⟨k+1⟩,none⟩⟩]

/-- The fresh forwarding functions, unlike the original resolve and
reject, are live. Both are registered on the adopted promise, with the
correct reaction kind and exactly the newly generated capability. -/
structure Forwarded (r : Realm) (f : Heap) (o other : ObjectId) (id : RecordId) (k j : Nat) : Prop where
  spent : Spent f id
  separate : id ≠ ⟨j⟩
  callbacks : Pair r f ⟨j⟩ ⟨k⟩ ⟨k+1⟩
  available : Available f ⟨j⟩ o
  pending : f.objects o = some (initial r.promiseProto)
  listening : hasState f other (relayState k)
  registered : f.objects other = some (attached r (.pending [] []) (capAt (k+2)) ⟨k⟩ ⟨k+1⟩)
  different : other ≠ o
  downstream : f.objects ⟨k+3⟩ = some (initial r.promiseProto)
  newPromise : (⟨k+3⟩ : ObjectId) ≠ o ∧ (⟨k+3⟩ : ObjectId) ≠ other
  downstreamResolve : Code r f ⟨k+4⟩ (.promiseClosure (.resolve ⟨j+2⟩ false))
  newRecord : Available f ⟨j+2⟩ ⟨k+3⟩

private theorem earlier (r : Realm) (h : Heap) (i k j : Nat) (other : ObjectId)
    (x : ObjectId) (ne : x ≠ other) :
    (afterThen r h i (k+2) (j+1) (.pending [] []) other ⟨k⟩ ⟨k+1⟩).objects x =
      (finish r (entered r ⟨i+11⟩ h) (k+2) (j+1)).objects x := by
  simp only [afterThen,staged,Heap.set,ite_eq_right ne]

private theorem resultCap (live : Installed r h i) (clear : Clear ⟨h,k+2⟩)
    (free : vacant h (j+1)) (pending : h.objects other = some (initial r.promiseProto)) :
    let final := afterThen r h i (k+2) (j+1) (.pending [] []) other ⟨k⟩ ⟨k+1⟩
    final.objects ⟨k+3⟩ = some (initial r.promiseProto) ∧
    Code r final ⟨k+4⟩ (.promiseClosure (.resolve ⟨j+2⟩ false)) ∧
    Available final ⟨j+2⟩ ⟨k+3⟩ := by
  intro final
  let inside := entered r ⟨i+11⟩ h
  have localInstall : Installed r inside i := ⟨live.ctor,live.proto,live.methods⟩
  obtain ⟨_,_,current,downstream,freshPair,_⟩ :=
    factory (caller := r) (opts := {}) (k := k+2) (j := j+1) localInstall clear free
  have avoids (x : ObjectId) (lo : k+2 ≤ x.id) : x ≠ other := by
    intro eq; subst x; cases pending.symm.trans (clear _ lo)
  have cOther : (⟨k+3⟩ : ObjectId) ≠ other := avoids _ (Nat.le_succ _)
  have aOther : (⟨k+4⟩ : ObjectId) ≠ other := avoids _ (Nat.le_add_right (k+2) 2)
  obtain ⟨cell,code,flavor,owner,callable⟩ := downstream.resolve.live
  let stage := finish r inside (k+2) (j+1)
  have eqC : final.objects ⟨k+3⟩ = stage.objects ⟨k+3⟩ :=
    earlier r h i k j other _ cOther
  have eqA : final.objects ⟨k+4⟩ = stage.objects ⟨k+4⟩ :=
    earlier r h i k j other _ aOther
  exact ⟨eqC.trans current,⟨cell,eqA.trans code,flavor,owner,callable⟩,freshPair⟩

theorem forward (live : Installed r h i) (source : h.objects o = some (initial r.promiseProto))
    (adopted : h.objects other = some (initial r.promiseProto)) (different : other ≠ o)
    (spent : Spent h id) (clear : Clear ⟨h,k⟩) (free : vacant h j) :
    let cb : JobCallback := ⟨⟨i+11⟩,none⟩
    ∃ f, Runs (ecmaDispatch caller opts) h (runPromiseJob r (.thenable o other cb))
          f (.ok (some (.object (capAt (k+2)).promise))) ∧
      f.promiseJobs = h.promiseJobs ∧ Forwarded r f o other id k j := by
  intro cb
  let δ := ecmaDispatch caller opts
  let made := supply r h o k ⟨j⟩
  let final := afterThen r made i (k+2) (j+1) (.pending [] []) other ⟨k⟩ ⟨k+1⟩
  have fresh := free ⟨j⟩ (Nat.le_refl _)
  obtain ⟨generated,pair,available,kept,tail⟩ :=
    supply_pair (caller := caller) (opts := opts) r o clear fresh
  have more : vacant made (j+1) := by
    intro x high
    change (store h ⟨j⟩ (.once (some o))).promiseRecords x = _
    have ne : x ≠ ⟨j⟩ := fun eq => by subst x; exact Nat.not_succ_le_self _ high
    simp only [store,ite_eq_right ne]
    exact free x (by omega)
  have pending : made.objects other = some (plain r (.pending [] [])) := kept.1 _ _ adopted
  obtain ⟨invoked,post,obs,unaffected,records⟩ :=
    standard_then (caller := caller) (opts := opts) (kept.installed live) pending
      pair.resolve pair.reject tail more
  have via : Runs δ made (hostCallJobCallback r.browser cb (.object other)
      [.object ⟨k⟩,.object ⟨k+1⟩]) final (.ok (.object (capAt (k+2)).promise)) :=
    (JobCallback.unchanged_call rfl (fun _ => rfl)).mpr invoked
  have executed : Runs δ h (runThenable r o other cb) final (.ok (.object (capAt (k+2)).promise)) :=
    Runs.bind_normal generated (Runs.bind_normal via.capture .done)
  have ne : id ≠ ⟨j⟩ := fun eq => by subst id; cases spent.symm.trans fresh
  have avoids (x : ObjectId) (lo : k ≤ x.id) : x ≠ other := by
    intro eq; subst x; cases adopted.symm.trans (clear _ lo)
  have conserve (fn : ObjectId) (lo : k ≤ fn.id) (side : Bool)
      (code : Code r made fn (.promiseClosure (.resolve ⟨j⟩ side))) :
      Code r final fn (.promiseClosure (.resolve ⟨j⟩ side)) := by
    obtain ⟨_,entry,op,realm,callable⟩ := code.live
    exact ⟨_,unaffected _ _ (avoids _ lo) entry,op,realm,callable⟩
  have cNe : (⟨k+3⟩ : ObjectId) ≠ o := by
    intro eq
    cases source.symm.trans (clear o (by rw [←eq]; exact Nat.le_add_right _ _))
  obtain ⟨current,direct,newPair⟩ := resultCap (other := other) (kept.installed live) tail more (kept.1 _ _ adopted)
  refine ⟨final,?_,obs.pending.mp ⟨_,_,rfl⟩,records _ _ (kept.2 _ _ spent),ne,
    ⟨conserve _ (Nat.le_refl _) _ pair.resolve,conserve _ (Nat.le_succ _) _ pair.reject⟩,
    records _ _ available,unaffected _ _ different.symm (kept.1 _ _ source),⟨_,true,post,rfl⟩,post,
    different,current,⟨cNe,avoids _ (Nat.le_add_right _ _)⟩,direct,newPair⟩
  exact Runs.bind_normal executed .done

/-- With an idle queue and no active script, run the actual oldest-job
rule. A valid realm context is supplied for the captured then action. -/
theorem oldest (live : Installed r h i) (source : h.objects o = some (initial r.promiseProto))
    (adopted : h.objects other = some (initial r.promiseProto)) (different : other ≠ o)
    (valid : Available h id o) (idle : h.contexts = []) (empty : h.promiseJobs = [])
    (clear : Clear ⟨h,k⟩) (free : vacant h j) (owner : ScriptOrModule → Realm) :
    let start := adopting r id o other yes i h
    let job : ScheduledPromiseJob := ⟨.thenable o other ⟨⟨i+11⟩,none⟩,some r,none⟩
    ∃ f, RunPromiseJob (ecmaDispatch caller opts) owner r start job f ∧
      f.promiseJobs = [] ∧ Forwarded r f o other id k j := by
  intro initialHeap job
  let ctx : ExecutionContext := {realm := r}
  let start := {initialHeap with contexts := [ctx],promiseJobs := []}
  have sp : Spent start id := stored _ _ _
  have current : Installed r start i := ⟨live.ctor,live.proto,live.methods⟩
  have remaining : vacant start j := by
    intro x high
    have ne : x ≠ id := fun eq => by subst x; cases valid.symm.trans (free _ high)
    change (store (entered r yes h) id (.once none)).promiseRecords x = _
    simp only [store,ite_eq_right ne]
    exact free _ high
  obtain ⟨last,ran,same,later⟩ := forward (caller := caller) (opts := opts)
    (o := o) (other := other) current source adopted different sp clear remaining
  have head : initialHeap.promiseJobs = [job] := by
    change h.promiseJobs ++ [⟨_,_,getActiveScriptOrModule (entered r yes h).contexts⟩] = _
    rw [empty]
    simp only [entered,idle]
    rfl
  have prep : PreparedForJob owner job [ctx] := by
    intro _
    exact ⟨by simp,rfl,fun _ bad => by contradiction⟩
  refine ⟨{last with contexts := []},.run idle head prep ran,same,?_,later.separate,?_,?_,?_,?_,later.registered,
    later.different,later.downstream,later.newPromise,?_,later.newRecord⟩
  · exact later.spent
  · exact same_code (h := last) (fun _ _ e => e) later.callbacks
  · exact later.available
  · exact later.pending
  · exact later.listening
  · obtain ⟨_,found,flavor,owner,callable⟩ := later.downstreamResolve.live
    exact ⟨_,found,flavor,owner,callable⟩

end Ecma262.Runtime.PromiseAudit.States
