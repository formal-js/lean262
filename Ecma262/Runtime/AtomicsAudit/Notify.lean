module

public import Ecma262.Runtime.AtomicsAudit.Read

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
variable {w : Waiters.Record} {ws : List Waiters.Record} {count : Option Nat}
  {cap : PromiseCapability} {x : Value}
def normalize : Extended → Option Nat
  | .inf false => none
  | .inf true => some 0
  | .finite z => some z.toNat

theorem count_iff :
    Runs δ h (AtomicWait.count r x) final (.ok count) ↔
      if x = .undefined then final = h ∧ count = none else
      ∃ z, Runs δ h (interpret (toIntegerOrInfinity r.options x)) final (.ok z) ∧
        count = normalize z := by
  unfold AtomicWait.count
  split
  · exact ⟨fun run => by cases run; exact ⟨rfl,rfl⟩, by rintro ⟨rfl,rfl⟩; exact .done⟩
  · constructor
    · intro run
      obtain ⟨_,z,coerce,next⟩ := normal run
      cases z with
      | inf b => cases b <;> cases next <;> exact ⟨_,coerce,rfl⟩
      | finite n => cases next; exact ⟨_,coerce,rfl⟩
    · rintro ⟨z,coerce,rfl⟩
      apply Runs.bind_normal coerce
      cases z with
      | inf b => cases b <;> exact .done
      | finite => exact .done

/-- The notifier never invokes the resolving function in a foreign realm.
A blocking notification wakes a sleeper. Only a local promise calls JS. -/
inductive Delivery (δ : Dispatch) (k : Waiters.Key) (w : Waiters.Record) : Heap → Heap → Prop
  | wake {h final : Heap} (step : Executes δ h (.waiter (.notify k w)) final (.ok .wake)) :
      Delivery δ k w h final
  | enqueue {h final : Heap} {cap : PromiseCapability} (step : Executes δ h (.waiter (.notify k w)) final
      (.ok (.enqueue target cap result))) : Delivery δ k w h final
  | resolve {h mid final : Heap} {cap : PromiseCapability} (step : Executes δ h (.waiter (.notify k w)) mid (.ok (.resolve cap result)))
      (call : Runs δ mid (Runtime.call (.object cap.resolve) .undefined
        [AtomicWait.resultValue result]) final (.ok y)) : Delivery δ k w h final

theorem delivery_iff :
    Runs δ h (AtomicWait.notifyWaiter k w) final (.ok ()) ↔ Delivery δ k w h final := by
  constructor
  · intro run
    obtain ⟨_,action,op,tail⟩ := normal run
    have step := HostLayer.issue_iff.mp op
    cases action with
    | wake => cases tail; exact .wake step
    | enqueue => cases tail; exact .enqueue step
    | resolve =>
      obtain ⟨_,_,called,done⟩ := normal tail
      cases done
      exact .resolve step called
  · intro delivery
    cases delivery with
    | wake step | enqueue step => exact .step step .done
    | resolve step called => exact .step step (called.bind_normal .done)

theorem notified {answer : Waiters.NotifyAction}
    (step : Executes δ h (.waiter (.notify k w)) final (.ok answer)) :
    ∃ before, Waiters.Access δ.host.isolatedWaiters δ.host.agentSignifier (.notify k w)
      h.waiters before ∧ action δ.host.agentSignifier before final.waiters (.notify k w) answer := by
  obtain ⟨_,_,_,_,access,op,rfl,eq⟩ := effect step
  cases eq
  exact ⟨_,access,action_of_step op⟩

theorem Delivery.local_call (delivery : Delivery δ k w h final)
    (promise : w.capability = some cap) (owner : w.agent = δ.host.agentSignifier) :
    ∃ mid y, Executes δ h (.waiter (.notify k w)) mid (.ok (.resolve cap w.result)) ∧
      Runs δ mid (call (.object cap.resolve) .undefined [AtomicWait.resultValue w.result])
        final (.ok y) := by
  cases delivery with
  | wake step =>
    obtain ⟨_,_,_,blocking,_⟩ := notified step
    rw [promise] at blocking; contradiction
  | enqueue step =>
    obtain ⟨_,_,_,_,other,_⟩ := notified step
    contradiction
  | resolve step called =>
    obtain ⟨_,_,_,cap',_,rfl,_⟩ := notified step
    cases Option.some.inj (promise.symm.trans cap')
    exact ⟨_,_,step,called⟩

theorem Delivery.foreign (delivery : Delivery δ k w h final)
    (promise : w.capability = some cap) (other : w.agent ≠ δ.host.agentSignifier) :
    ∃ before, Waiters.Access δ.host.isolatedWaiters δ.host.agentSignifier (.notify k w)
      h.waiters before ∧ final.waiters = (before.popNotification k).enqueue w.agent cap w.result := by
  cases delivery with
  | wake step =>
    obtain ⟨_,_,_,blocking,_⟩ := notified step
    rw [promise] at blocking; contradiction
  | resolve step _ =>
    obtain ⟨_,_,_,_,owner,_⟩ := notified step
    contradiction
  | enqueue step =>
    obtain ⟨_,access,_,cap',_,rfl,rfl,eq⟩ := notified step
    cases Option.some.inj (promise.symm.trans cap')
    exact ⟨_,access,eq⟩

inductive Deliveries (δ : Dispatch) (k : Waiters.Key) :
    Heap → List Waiters.Record → Heap → Prop
  | nil {h : Heap} : Deliveries δ k h [] h
  | cons {h mid final : Heap} {w : Waiters.Record} {ws : List Waiters.Record} (first : Delivery δ k w h mid) (rest : Deliveries δ k mid ws final) :
      Deliveries δ k h (w :: ws) final

def loop (k : Waiters.Key) (ws : List Waiters.Record) : Program Unit :=
  forIn ws () fun waiter _ => do
    AtomicWait.notifyWaiter k waiter
    return .yield ()

theorem cons (k : Waiters.Key) (w : Waiters.Record) (ws : List Waiters.Record) :
    loop k (w :: ws) = Program.bind (AtomicWait.notifyWaiter k w) (fun _ => loop k ws) := by
  simp only [loop,List.forIn_cons,Bind.bind,Program.bind_assoc]
  rfl

theorem loop_iff : Runs δ h (loop k ws) final (.ok ()) ↔ Deliveries δ k h ws final := by
  induction ws generalizing h with
  | nil =>
    constructor
    · intro run; cases run; exact .nil
    · intro delivered; cases delivered; exact .done
  | cons w ws ih =>
    rw [cons]
    constructor
    · intro run
      obtain ⟨_,_,a,b⟩ := normal run
      exact .cons (delivery_iff.mp a) (ih.mp b)
    · intro delivered
      cases delivered with
      | cons a b => exact Runs.bind_normal (delivery_iff.mpr a) (ih.mpr b)

/-- The count and ordering refer to the queue at the remove transition,
after any allowed interleavings, before any resolving function is called. -/
theorem removed (step : Executes δ h (.waiter (.removeMany k count)) final (.ok ws)) :
    ∃ before, Waiters.Access δ.host.isolatedWaiters δ.host.agentSignifier (.removeMany k count)
        h.waiters before ∧
      let queue := (before.lists k).waiters
      let n := min (count.getD queue.length) queue.length
      ws = queue.take n ∧ ws.length = n ∧
        (final.waiters.lists k).waiters = queue.drop n ∧ final.waiters.pending k = ws := by
  obtain ⟨before,_,_,_,access,op,rfl,eq⟩ := effect step
  cases eq
  obtain ⟨rfl,rfl⟩ := action_of_step op
  refine ⟨before,access,?_⟩
  simp [Waiters.State.removeWaiters,Waiters.State.setWaiters,Waiters.State.modify,
    Nat.min_assoc]

def Notified (δ : Dispatch) (h final : Heap) (count : Option Nat)
    (k : Waiters.Key) (v : Value) :=
  ∃ acquired popped notified ws,
    Executes δ h (.waiter (.enter k)) acquired (.ok ()) ∧
    Executes δ acquired (.waiter (.removeMany k count)) popped (.ok ws) ∧
    Deliveries δ k popped ws notified ∧
    Executes δ notified (.waiter (.leave k)) final (.ok ()) ∧
    v = .number (.ofInt ws.length)

def inQueue (count : Option Nat) (k : Waiters.Key) : Program Value := do
  AtomicWait.issue (.enter k)
  let ws ← AtomicWait.issue (.removeMany k count)
  for waiter in ws do AtomicWait.notifyWaiter k waiter
  AtomicWait.issue (.leave k)
  return .number (.ofInt ws.length)

theorem queue_iff :
    Runs δ h (inQueue count k) final (.ok v) ↔ Notified δ h final count k v := by
  constructor
  · intro run
    obtain ⟨_,_,acquire,a⟩ := normal run
    obtain ⟨_,_,remove,b⟩ := normal a
    obtain ⟨_,_,deliver,c⟩ := normal b
    obtain ⟨_,_,leave,done⟩ := normal c
    cases done
    exact ⟨_,_,_,_,HostLayer.issue_iff.mp acquire,HostLayer.issue_iff.mp remove,
      loop_iff.mp deliver,HostLayer.issue_iff.mp leave,rfl⟩
  · rintro ⟨_,_,_,_,acquire,remove,deliver,leave,rfl⟩
    apply Runs.bind_normal (HostLayer.issue_iff.mpr acquire)
    apply Runs.bind_normal (HostLayer.issue_iff.mpr remove)
    exact Runs.bind_normal (loop_iff.mpr deliver) (.step leave .done)

def Notification (δ : Dispatch) (r : Realm) (args : List Value) (h final : Heap) (v : Value) :=
  ∃ h₁ h₂ h₃ w pos count buf,
    Runs δ h (validateIntegerTypedArray (argument args 0) true) h₁ (.ok w) ∧
    Runs δ h₁ (validateAtomicAccess r w (argument args 1)) h₂ (.ok pos) ∧
    Runs δ h₂ (AtomicWait.count r (argument args 2)) h₃ (.ok count) ∧
    Runs δ h₃ (bufferSlots w.view.buffer) h₃ (.ok buf) ∧
    match buf.data with
    | some (.shared block capacity) =>
      ∃ k, Waiters.getWaiterList block capacity pos = some k ∧ Notified δ h₃ final count k v
    | _ => final = h₃ ∧ v = .number .zero

theorem notify_iff :
    Runs δ h (atomicNotify r args) final (.ok v) ↔ Notification δ r args h final v := by
  unfold atomicNotify
  constructor
  · intro run
    obtain ⟨_,_,validate,a⟩ := normal run
    obtain ⟨_,_,index,b⟩ := normal a
    obtain ⟨_,_,coerce,c⟩ := normal b
    obtain ⟨_,buf,slot,d⟩ := normal c
    obtain ⟨rfl,_⟩ := slots.mp slot
    refine ⟨_,_,_,_,_,_,buf,validate,index,coerce,slot,?_⟩
    cases data : buf.data with
    | none => rw [data] at d; cases d; exact ⟨rfl,rfl⟩
    | some block =>
      rw [data] at d
      cases block with
      | packed => cases d; exact ⟨rfl,rfl⟩
      | shared =>
        obtain ⟨_,_,list,tail⟩ := normal d
        obtain ⟨rfl,key⟩ := needed list
        exact ⟨_,key,queue_iff.mp tail⟩
  · rintro ⟨_,_,_,_,_,_,buf,validate,index,coerce,slot,result⟩
    apply Runs.bind_normal validate
    apply Runs.bind_normal index
    apply Runs.bind_normal coerce
    apply Runs.bind_normal slot
    cases data : buf.data with
    | none =>
      rw [data] at result
      obtain ⟨rfl,rfl⟩ := result
      exact .done
    | some block =>
      rw [data] at result
      cases block with
      | packed =>
        obtain ⟨rfl,rfl⟩ := result
        exact .done
      | shared =>
        obtain ⟨_,key,notified⟩ := result
        simp only [key]
        exact .step .resolve (queue_iff.mpr notified)

theorem Installed.notify_iff (installed : Installed r h) (link : Link r h .notify fn) :
    Runs dispatch h (publicCall r .notify args) final (.ok v) ↔
    ∃ stop, Notification dispatch r args (enter h r fn) stop v ∧
      final = {stop with contexts := h.contexts} := by
  rw [installed.success link]
  simp only [program,AtomicsAudit.notify_iff]

end Ecma262.Runtime.AtomicsAudit
