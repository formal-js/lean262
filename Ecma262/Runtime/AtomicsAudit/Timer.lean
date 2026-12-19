module

public import Ecma262.Runtime.AtomicsAudit.Async
public import Ecma262.Runtime.AtomicsAudit.Notify

@[expose] public section

namespace Ecma262.Runtime.AtomicsAudit
open StandardObjects
open WeakConstructors (Entry enter wrap)
open Memory.Waiters (Deadline)
open AtomicWait (Mode Destination)
open CollectionKeys (normal)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {fn err : ObjectId} {op : Method} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {v : Value} {k : Memory.Waiters.Key}
local notation "dispatch" => ecmaDispatch initial opts host policy

open Memory
variable {w : Waiters.Record} {ws : List Waiters.Record} {cap : PromiseCapability}
  {time : Waiters.Time} {job : ScheduledWaitTimeout} {elapsed : Waiters.Time}

/-- The delayed callback tests membership under the lock. A stale job only
leaves. A live job must observe a due deadline, expire this record and issue
the local resolution before leaving. -/
inductive Timer (δ : Dispatch) (k : Waiters.Key) (w : Waiters.Record) : Heap → Heap → Prop
  | stale {h acquired absent final}
      (enter : Executes δ h (.waiter (.enter k)) acquired (.ok ()))
      (missing : Executes δ acquired (.waiter (.contains k w)) absent (.ok false))
      (leave : Executes δ absent (.waiter (.leave k)) final (.ok ())) : Timer δ k w h final
  | live {h acquired present sampled expired notified final now}
      (enter : Executes δ h (.waiter (.enter k)) acquired (.ok ()))
      (member : Executes δ acquired (.waiter (.contains k w)) present (.ok true))
      (clock : Executes δ present .now sampled (.ok now))
      (due : Waiters.Deadline.due w.timeoutTime now.val)
      (owner : w.agent = δ.host.agentSignifier)
      (expire : Executes δ sampled (.waiter (.expire k w now.val)) expired
        (.ok {w with result := .timedOut}))
      (delivery : Delivery δ k {w with result := .timedOut} expired notified)
      (leave : Executes δ notified (.waiter (.leave k)) final (.ok ())) : Timer δ k w h final

theorem timer_iff :
    Runs δ h (AtomicWait.timeoutJob k w) final (.ok ()) ↔ Timer δ k w h final := by
  constructor
  · intro run
    obtain ⟨_,_,acquire,a⟩ := normal run
    obtain ⟨_,present,member,b⟩ := normal a
    cases present
    · exact .stale (HostLayer.issue_iff.mp acquire) (HostLayer.issue_iff.mp member)
        (HostLayer.issue_iff.mp b)
    · obtain ⟨_,_,clock,c⟩ := normal b
      obtain ⟨_,_,expire,d⟩ := normal c
      obtain ⟨_,_,notification,leave⟩ := normal d
      have expired := HostLayer.issue_iff.mp expire
      obtain ⟨_,_,_,_,_,step,_,eq⟩ := effect expired
      cases eq
      obtain ⟨due,owner,_,_,rfl⟩ := action_of_step step
      exact .live (HostLayer.issue_iff.mp acquire) (HostLayer.issue_iff.mp member)
        (HostLayer.issue_iff.mp clock) due owner expired
        (delivery_iff.mp notification) (HostLayer.issue_iff.mp leave)
  · intro timer
    cases timer with
    | stale enter absent leave => exact .step enter (.step absent (.step leave .done))
    | live enter present now _ _ expired notification leave =>
      refine .step enter (.step present (.step now (.step expired ?_)))
      simp only [Program.bind]
      exact Runs.bind_normal (delivery_iff.mpr notification) (.step leave .done)

theorem timer_run :
    AtomicWait.RunTimeoutJob δ h job elapsed final ↔
    h.contexts = [] ∧ elapsed.atLeast job.delay ∧ job.realm.agentSignifier = δ.host.agentSignifier ∧
    ∃ left right stack stop,
      (∀ ctx : ExecutionContext, ctx ∈ stack → ctx.realm.agentSignifier = δ.host.agentSignifier) ∧
      h.waitTimeouts = left ++ job :: right ∧
      Timer δ job.key job.record {h with contexts := {realm := job.realm} :: stack, waitTimeouts := left ++ right} stop ∧
      final = {stop with contexts := []} := by
  constructor
  · intro go
    cases go with
    | run idle pending ready owner localStack execute =>
      exact ⟨idle,ready,owner,_,_,_,_,localStack,pending,timer_iff.mp execute,rfl⟩
  · rintro ⟨idle,ready,owner,_,_,_,_,localStack,pending,timer,rfl⟩
    exact .run idle pending ready owner localStack (timer_iff.mpr timer)

theorem timer_behavior (timer : Timer δ k w h final) (promise : w.capability = some cap) :
    (∃ acquired after, Executes δ h (.waiter (.enter k)) acquired (.ok ()) ∧
      w ∉ (after.waiters.lists k).waiters ∧
      Executes δ acquired (.waiter (.contains k w)) after (.ok false) ∧
      Executes δ after (.waiter (.leave k)) final (.ok ())) ∨
    (w.agent = δ.host.agentSignifier ∧ ∃ present sampled now expired notified resolved y,
      Executes δ present .now sampled (.ok now) ∧ Waiters.Deadline.due w.timeoutTime now.val ∧
      Executes δ sampled (.waiter (.expire k w now.val)) expired
        (.ok {w with result := .timedOut}) ∧
      Executes δ expired (.waiter (.notify k {w with result := .timedOut})) notified
        (.ok (.resolve cap .timedOut)) ∧
      Runs δ notified (call (.object cap.resolve) .undefined [.string (lit "timed-out")])
        resolved (.ok y) ∧ Executes δ resolved (.waiter (.leave k)) final (.ok ())) := by
  cases timer with
  | stale enter absent leave =>
    obtain ⟨_,_,_,_,_,step,rfl,eq⟩ := effect absent
    cases eq
    obtain ⟨no,rfl⟩ := action_of_step step
    exact .inl ⟨_,_,enter,(fun mem => Bool.false_ne_true (no.mpr mem)),absent,leave⟩
  | live _ _ now due owner expire delivery leave =>
    obtain ⟨_,_,notify,called⟩ := delivery.local_call promise owner
    exact .inr ⟨owner,_,_,_,_,_,_,_,now,due,expire,notify,called,leave⟩

/-- A live deadline and a valid UTC sample do not imply a valid host
delay. The clock may advance between computing the unrounded deadline
and requesting HostEnqueueTimeoutJob. -/
theorem host_domain {clock : Nat → Date.Time} (provided : δ.host.clock = some clock)
    (finite : w.timeoutTime = some time) :
    (∃ stop out, Runs δ h (AtomicWait.enqueueAtomicsWaitAsyncTimeoutJob r k w) stop out) ↔
      let delay := time.toNumber.subtract (.ofInt (clock h.timeReads).val)
      delay.isFinite = true ∧ delay.lessThan .zero = some false := by
  simp only [fin_iff finite,Scheduled,finite]
  constructor
  · rintro ⟨_,_,⟨_,_,clock,valid,positive,_⟩,_⟩
    obtain ⟨eq,_⟩ := (sampled clock).2.2.2.2 _ provided
    cases eq
    exact ⟨valid,positive⟩
  · rintro ⟨valid,positive⟩
    exact ⟨_,_,⟨_,_,.now provided,valid,positive,rfl⟩,rfl⟩

end Ecma262.Runtime.AtomicsAudit
