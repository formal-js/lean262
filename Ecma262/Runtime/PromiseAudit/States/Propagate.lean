module

public import Ecma262.Runtime.PromiseAudit.States.Forward
public import Ecma262.Runtime.PromiseAudit.States.Delivery

@[expose] public section

namespace Ecma262.Runtime.PromiseAudit.States
open HostLayer

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {h : Heap} {r caller : Realm} {o other : ObjectId} {id : RecordId}
    {opts : ScriptSyntax.Options} {k j : Nat} {reject : Bool} {v : Value}

def receiver (k : Nat) (reject : Bool) : ObjectId := if reject then ⟨k+1⟩ else ⟨k⟩
def reaction (k : Nat) (reject : Bool) : PromiseReaction :=
  ⟨some (capAt (k+2)),reject,some ⟨receiver k reject,none⟩⟩

def listeningCell (r : Realm) (k : Nat) :=
  attached r (.pending [] []) (capAt (k+2)) ⟨k⟩ ⟨k+1⟩

def updated (r : Realm) (k : Nat) (reject : Bool) (v : Value) :=
  Rejections.settled (listeningCell r k) (outcome reject v) true

def submitted (r : Realm) (h : Heap) (other : ObjectId) (k : Nat) (reject : Bool) (v : Value) :=
  Fields.posted (h.set other (updated r k reject v)) (.reaction (reaction k reject) v) (some r)

theorem untouched {fn : ObjectId} {op : Builtin} (code : Code r h fn op)
    (atOther : h.objects other = some (listeningCell r k)) : fn ≠ other := by
  intro eq
  subst fn
  obtain ⟨_,found,flavor,_⟩ := code.live
  cases found.symm.trans atOther
  contradiction

theorem Forwarded.receiverCode (info : Forwarded r h o other id k j) (side : Bool) :
    Code r h (receiver k side) (.promiseClosure (.resolve ⟨j⟩ side)) := by
  cases side
  · exact info.callbacks.resolve
  · exact info.callbacks.reject

/-- The second promise has already been handled by the forwarding pair.
Its settlement emits a single job carrying the correct continuation and
payload. The job is never run during that settlement. -/
theorem Forwarded.submit (info : Forwarded r h o other id k j) (reject : Bool) (v : Value) :
    Runs (ecmaDispatch caller opts) h
      (if reject then rejectPromise r other v else fulfillPromise r other v)
      (submitted r h other k reject v) (.ok ()) := by
  let cell := updated r k reject v
  have code : Code r (h.set other cell) (receiver k reject) (.promiseClosure (.resolve ⟨j⟩ reject)) :=
    preserve (info.receiverCode reject)
      (Heap.get_other _ _ _ _ (untouched (info.receiverCode reject) info.registered))
  have post := enqueue (caller := caller) (opts := opts) code (capAt (k+2)) reject v
  have doBatch : Runs (ecmaDispatch caller opts) (h.set other cell)
      (triggerPromiseReactions r [reaction k reject] v) (submitted r h other k reject v) (.ok ()) :=
    Runs.bind_normal post .done
  have registered : h.objects other = some (listeningCell r k) := info.registered
  have slots : (listeningCell r k).promise = some
      ⟨.pending [reaction k false] [reaction k true],true⟩ := rfl
  cases reject
  · exact (Rejections.fulfill_iff registered slots).mpr doBatch
  · exact (Rejections.reject_iff registered slots).mpr doBatch

def authorized (r : Realm) (h : Heap) (other : ObjectId) (k : Nat) (reject : Bool) (v : Value) :=
  {(submitted r h other k reject v) with contexts := [{realm := r}], promiseJobs := []}

def reacted (r : Realm) (h : Heap) (o other : ObjectId) (k j : Nat) (reject : Bool) (v : Value) :=
  let start := authorized r h other k reject v
  let handled := delivered r start o ⟨j⟩ reject v
  delivered r handled ⟨k+3⟩ ⟨j+2⟩ false .undefined

/-- The handler uses the new pair, settles the adopting promise, and
returns undefined. The reaction then fulfills the distinct promise
returned by the internal then call with that undefined value. -/
theorem Forwarded.react (info : Forwarded r h o other id k j) (direct : Direct reject v) :
    let start := authorized r h other k reject v
    let final := reacted r h o other k j reject v
    Runs (ecmaDispatch caller opts) start (runPromiseJob r (.reaction (reaction k reject) v))
      final (.ok (some .undefined)) ∧
      hasState final o (outcome reject v) ∧ hasState final other (outcome reject v) ∧
      hasState final ⟨k+3⟩ (.fulfilled .undefined) ∧
      Spent final id ∧ Spent final ⟨j⟩ ∧ Spent final ⟨j+2⟩ ∧ final.promiseJobs = [] := by
  intro start final
  let δ := ecmaDispatch caller opts
  let handled := delivered r start o ⟨j⟩ reject v
  have read (x : ObjectId) (ne : x ≠ other) : start.objects x = h.objects x :=
    Heap.get_other _ _ _ _ ne
  have receiving := info.receiverCode reject
  have fn : Code r start (receiver k reject) (.promiseClosure (.resolve ⟨j⟩ reject)) :=
    preserve receiving (read _ (untouched receiving info.registered))
  have a : start.objects o = some (initial r.promiseProto) :=
    (read _ info.different.symm).trans info.pending
  have callA : Runs δ start (call (.object (receiver k reject)) .undefined [v])
      handled (.ok .undefined) := send fn a info.available direct
  have job : Runs δ start (hostCallJobCallback r.browser ⟨receiver k reject,none⟩ .undefined [v])
      handled (.ok .undefined) := (JobCallback.unchanged_call rfl (fun _ => rfl)).mpr callA
  obtain ⟨atO,empty,old,records,unchanged,_⟩ := delivered_at r start o ⟨j⟩ reject v
  have initialC := (read _ info.newPromise.2).trans info.downstream
  have pending : handled.objects ⟨k+3⟩ = some (initial r.promiseProto) :=
    (old _ info.newPromise.1).trans initialC
  have resolv : Code r start ⟨k+4⟩ (.promiseClosure (.resolve ⟨j+2⟩ false)) :=
    preserve info.downstreamResolve (read _ (untouched info.downstreamResolve info.registered))
  have live : Code r handled ⟨k+4⟩ (.promiseClosure (.resolve ⟨j+2⟩ false)) :=
    preserve resolv (old _ (away (s := .pending [] []) resolv a))
  have valid : Available handled ⟨j+2⟩ ⟨k+3⟩ :=
    (records _ (by simp)).trans info.newRecord
  have more : Runs δ handled (call (.object ⟨k+4⟩) .undefined [.undefined])
      final (.ok .undefined) := send live pending valid (by intro _ _ bad; contradiction)
  have ne : id ≠ ⟨j+2⟩ := fun eq => by subst id; cases info.spent.symm.trans info.newRecord
  obtain ⟨c,spent,earlier,readId,same,_⟩ := delivered_at r handled ⟨k+3⟩ ⟨j+2⟩ false .undefined
  refine ⟨?_,⟨_,false,(earlier _ info.newPromise.1.symm).trans atO,rfl⟩,
    ⟨updated r k reject v,true,?_,rfl⟩,⟨_,false,c,rfl⟩,
    (readId _ ne).trans ((records _ info.separate).trans info.spent),
    (readId _ (by simp)).trans empty,spent,same.trans unchanged⟩
  · exact Runs.bind_normal job.capture (Runs.bind_normal more .done)
  · exact (earlier _ info.newPromise.2.symm).trans
      ((old _ info.different).trans (Heap.get_set _ _ _))


/-- Conditional propagation, without a progress assumption. If settlement
takes place with the forwarding reactions still attached and with no
earlier jobs, the host's oldest-job transition can put both promises in
the same settled state with the same value. The separate capability
returned by the internal then is fulfilled with undefined. -/
theorem Forwarded.propagate (info : Forwarded r h o other id k j)
    (idle : h.contexts = []) (quiet : h.promiseJobs = []) (owner : ScriptOrModule → Realm)
    (direct : Direct reject v) :
    let δ := ecmaDispatch caller opts
    let job : ScheduledPromiseJob := ⟨.reaction (reaction k reject) v,some r,none⟩
    ∃ after final,
      Runs δ h (if reject then rejectPromise r other v else fulfillPromise r other v) after (.ok ()) ∧
      after.promiseJobs = [job] ∧ hasState after o (.pending [] []) ∧
      hasState after other (outcome reject v) ∧
      RunPromiseJob δ owner r after job final ∧
      hasState final o (outcome reject v) ∧ hasState final other (outcome reject v) ∧
      Settled (outcome reject v) ∧ hasState final ⟨k+3⟩ (.fulfilled .undefined) ∧
      Spent final id ∧ Spent final ⟨j⟩ ∧ Spent final ⟨j+2⟩ ∧ final.promiseJobs = [] := by
  intro δ job
  let after := submitted r h other k reject v
  let last := reacted r h o other k j reject v
  let ctx : ExecutionContext := {realm := r}
  have scheduled : after.promiseJobs = [job] := by
    change h.promiseJobs ++ [⟨.reaction (reaction k reject) v,some r,getActiveScriptOrModule h.contexts⟩] = _
    rw [quiet,idle]
    rfl
  have prep : PreparedForJob owner job [ctx] := by
    intro _
    exact ⟨by simp,rfl,fun _ bad => by contradiction⟩
  obtain ⟨ran,first,second,third,root,forward,returned,empty⟩ :=
    info.react (caller := caller) (opts := opts) direct
  have step : RunPromiseJob δ owner r after job {last with contexts := []} :=
    .run idle scheduled prep ran
  have closed : Settled (outcome reject v) := by cases reject <;> simp [Settled,Pending,outcome]
  exact ⟨after,_,info.submit reject v,scheduled,
    ⟨_,false,(Heap.get_other _ _ _ _ info.different.symm).trans info.pending,rfl⟩,
    ⟨updated r k reject v,true,Heap.get_set _ _ _,rfl⟩,step,first,second,closed,third,
    root,forward,returned,empty⟩

end Ecma262.Runtime.PromiseAudit.States
