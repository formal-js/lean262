module

public import Ecma262.Memory.Waiters.Choose
public import Ecma262.Memory.Waiters.Instant
public import Ecma262.Runtime.Core

@[expose] public section

namespace Ecma262.Runtime.Runner.Waiters
open Memory.Waiters

structure Done (δ : Dispatch) (h : Heap) (cmd : Command α) where
  heap : Heap
  out : α
  proof : Executes δ h cmd heap (.ok out)

/-- No other agent takes a step during the search. The command still
uses the shared transition relation, including the protocol guard. -/
def command (δ : Dispatch) (h : Heap) (op : Op α) : Except String (Done δ h (.waiter op)) :=
  let a := δ.host.agentSignifier
  letI := decProtocol a op
  if valid : Op.protocol a op then
    match choose a h.memoryEvents.length δ.host.agentCanSuspend h.waiters op with
    | .ok choice => .ok ⟨_,_,.waiter (.localStep valid) choice.step⟩
    | .error reason => .error s!"waiter step unavailable ({repr reason})"
  else .error "invalid waiter protocol operation"

def sample (δ : Dispatch) (h : Heap) (floor : Date.Time) : Except String (Done δ h .now) :=
  match present : δ.host.clock with
  | some _ => .ok ⟨_,_,.now present⟩
  | none =>
    if virtual : δ.host.virtualClock = true then
      let t := Instant.later h.lastUTC floor
      have later : h.lastUTC.val ≤ t.val := by unfold t; rw [Instant.later_val]; omega
      .ok ⟨_,_,.virtualNow virtual present later⟩
    else .error "no host clock"

def resume (δ : Dispatch) (h : Heap) (k : Memory.Waiters.Key) (w : Record) :
    Except String (Done δ h (.resumeWait k w)) :=
  match command δ h (.resume k w none) with
  | .ok done => .ok ⟨_,_,.resumeNotified done.proof⟩
  | .error _ => do
    let floor := (Instant.alarm h.lastUTC.val.toNat w.timeoutTime).getD h.lastUTC
    let clock ← sample δ h floor
    match command δ clock.heap (.resume k w (some clock.out.val)) with
    | .ok done => return ⟨_,_,.resumeTimeout clock.proof done.proof⟩
    | .error reason => throw s!"agent remains suspended — {reason}"

def enqueue (δ : Dispatch) (h : Heap) (r : Realm) (k : Memory.Waiters.Key)
    (w : Record) (delay : Number) : Except String (Done δ h (.enqueueWaitTimeout r k w delay)) :=
  if finite : Number.isFinite delay = true then
    if nonnegative : Number.lessThan delay .zero = some false then
      .ok ⟨_,_,.enqueueWaitTimeout finite nonnegative⟩
    else .error "negative waitAsync job delay"
  else .error "non-finite waitAsync job delay"

end Ecma262.Runtime.Runner.Waiters
