module

public import Ecma262.Runtime.AsyncFromSyncAudit.Capability
public import Ecma262.Runtime.JobSchedule
public import Ecma262.Runtime.AtomicsAudit.Notify

@[expose] public section

namespace Ecma262.Runtime.WaitDelivery
open Memory
open JobSchedule (Job RunJobAt)
open AtomicWait (resultValue)
open PromiseAudit PromiseAudit.States
open AsyncFromSyncAudit (Cap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def home (r : Realm) (a : Nat) := {r with agentSignifier := a}

def env (r : Realm) : JobSchedule.Environment where
  initial := home r
  dispatch a := ecmaDispatch (home r a) {} {agentSignifier := a,virtualClock := true}
  prepare a job := .issue (.replaceContexts [{realm := job.realm.getD (home r a)}])
  cleanup _ _ := .issue (.replaceContexts [])

def prepared (r : Realm) (h : Heap) := {h with contexts := [{realm := r}]}

def pop (h : Heap) (target : Nat) (rest : List (PromiseCapability × Waiters.Result)) :=
  {h with waiters := {h.waiters with jobs := Waiters.State.modify h.waiters.jobs target rest}}

def settled (r : Realm) (h : Heap) (cap : PromiseCapability) (id : RecordId) (result : Waiters.Result) :=
  delivered r h cap.promise id false (resultValue result)

variable {r caller : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {h z : Heap} {a : Nat} {cap : PromiseCapability}
  {id : RecordId} {out : Waiters.Result} {δ : Dispatch}
local notation "dispatch" => ecmaDispatch caller opts host policy

theorem local_agent (r : Realm) (a : Nat) : (env r).localAgent a := ⟨rfl,rfl⟩

theorem ready {j : Job} (realm : j.realm = some r) (kind : j = .resolve r cap out) :
    j.ready r.agentSignifier (prepared r h) := by
  refine ⟨fun _ eq => by cases Option.some.inj (realm.symm.trans eq); rfl,?_,?_⟩
  · intro ctx mem; cases List.mem_singleton.mp mem; rfl
  · subst j; trivial

/-- Realm lookup at enqueue time uses only owner-local object identities.
Even if two agents use the same local addresses, no foreign function is
read or invoked by the notifying agent. -/
theorem origin (live : Cap r h cap id) :
    ∃ c, h.objects cap.resolve = some c ∧ c.realm = some r ∧
      Runs δ h (getFunctionRealm r cap.resolve) h (.ok r) := by
  obtain ⟨c,seen,_,owner,_⟩ := live.pair.resolve.live
  exact ⟨c,seen,owner,CollectionInstances.realm_of r r seen owner⟩

theorem resolves (live : Cap r h cap id) (out : Waiters.Result) :
    Runs dispatch h (AtomicWait.resolveInAgentJob host.agentSignifier cap out)
      (settled r h cap id out) (.ok ()) := by
  let value := resultValue out
  let pre := store (entered r cap.resolve h) id (.once none)
  have source : pre.objects cap.promise = some (initial r.promiseProto) := live.pending
  have ok : Runs dispatch pre (resolvePromiseValue r cap.promise value)
      (pre.set cap.promise (plain r (.fulfilled value))) (.ok ()) := by
    have primitive : resolvePromiseValue r cap.promise value = fulfillPromise r cap.promise value := by
      cases out <;> rfl
    rw [primitive]
    exact (HostLayer.Rejections.fulfill_iff source (fs := []) (rs := []) (flag := false) rfl).mpr .done
  have called := attempt (side := false) live.pair.resolve live.openPair .undefined value [] ok
  refine .step .agentSignifier ?_
  change Runs dispatch h (if host.agentSignifier = host.agentSignifier then
      AtomicWait.resolve cap out else required none) _ _
  rw [ite_eq_left rfl]
  exact Runs.bind_normal called .done

theorem fulfilled (r : Realm) (h : Heap) (cap : PromiseCapability) (id : RecordId)
    (out : Waiters.Result) :
    let f := settled r h cap id out
    f.objects cap.promise = some (plain r (.fulfilled (resultValue out))) ∧ Spent f id ∧
      f.waiters = h.waiters ∧ f.promiseJobs = h.promiseJobs ∧ f.contexts = h.contexts :=
  ⟨Heap.get_set ..,stored _ _ _,rfl,rfl,rfl⟩

/-- The generic job is not required to be FIFO. Choose an occurrence
at any position. The selected resolver and its realm are those found
in the owner's own heap. -/
theorem dequeue {left right : List (PromiseCapability × Waiters.Result)}
    (awake : h.waiters.sleeping δ.host.agentSignifier = none)
    (free : ∀ k, h.waiters.owner k ≠ some δ.host.agentSignifier)
    (queued : h.waiters.jobs δ.host.agentSignifier = left ++ (cap,out) :: right) :
    Executes δ h (.waiter .dequeue) (pop h δ.host.agentSignifier (left ++ right))
      (.ok (cap,out)) :=
  .waiter (op := .dequeue) (before := h.waiters) (emit := false) (.localStep trivial) (.dequeue awake free queued)

theorem delivery {left right : List (PromiseCapability × Waiters.Result)}
    (idle : h.contexts = []) (awake : h.waiters.sleeping r.agentSignifier = none)
    (free : ∀ k, h.waiters.owner k ≠ some r.agentSignifier)
    (queued : h.waiters.jobs r.agentSignifier = left ++ (cap,out) :: right)
    (live : Cap r h cap id) :
    let selected := pop h r.agentSignifier (left ++ right)
    let done := settled r (prepared r selected) cap id out
    let final := {done with contexts := []}
    AtomicWait.RunResolveInAgentJob ((env r).dispatch r.agentSignifier) h cap out final ∧
    RunJobAt (env r) r.agentSignifier h (.resolve r cap out) (prepared r selected) done final ∧
    final.objects cap.promise = some (plain r (.fulfilled (resultValue out))) ∧
    Spent final id ∧ final.waiters.jobs r.agentSignifier = left ++ right := by
  intro selected done final
  let δ := (env r).dispatch r.agentSignifier
  have step : Executes δ h (.waiter .dequeue) selected (.ok (cap,out)) :=
    dequeue (left := left) (right := right) awake free queued
  obtain ⟨c,found,owner,lookup⟩ := origin (δ := δ) (h := selected) (live.keep ⟨fun _ _ t => t,fun _ _ t => t⟩)
  have invoke : Runs δ (prepared r selected) (AtomicWait.resolveInAgentJob r.agentSignifier cap out)
      done (.ok ()) :=
    resolves (caller := home r r.agentSignifier) (opts := {}) (policy := none)
      (host := {agentSignifier := r.agentSignifier,virtualClock := true}) (h := prepared r selected) (live.keep ⟨fun _ _ t => t,fun _ _ t => t⟩) out
  refine ⟨.run (stack := []) idle step found owner lookup rfl (by simp) invoke,
    .run (local_agent ..) idle (.resolve step found owner lookup) (.step .replaceContexts .done)
      (ready rfl rfl) (.resolve invoke) (.step .replaceContexts .done) rfl,
    Heap.get_set ..,stored _ _ _,?_⟩
  exact ite_eq_left rfl

end Ecma262.Runtime.WaitDelivery
