module

public import Ecma262.Runtime.Atomics
public import Ecma262.Runtime.PromiseCore

@[expose] public section

namespace Ecma262.Runtime
open Ecma262.Memory

def agentSignifier : Program Nat := .issue .agentSignifier
def agentCanSuspend : Program Bool := .issue .agentCanSuspend

namespace AtomicWait

inductive Mode where | sync | «async»
  deriving DecidableEq

def issue (op : Waiters.Op α) : Program α := .issue (.waiter op)

/-- None is +∞. The unit for finite durations is 2^(-1074) ms, preserving
even the smallest positive binary64 value until the real deadline is formed. -/
def realTimeout : Number → Option Nat
  | .nan | .inf false => none
  | .inf true | .finite true _ => some 0
  | .finite false m => some (Number.ticks m)

def count (r : Realm) (v : Value) : Program (Option Nat) := do
  if v = .undefined then return none
  match ← interpret (toIntegerOrInfinity r.options v) with
  | .inf false => return none
  | .inf true => return some 0
  | .finite z => return some z.toNat

def expected (r : Realm) (element : Buffer.Element) (v : Value) : Program Value := do
  match element with
  | .i64 => return .bigint (← interpret (toBigInt64 r.options v))
  | .i32 => return .number (← interpret (toInt32 r.options v))
  | _ => required none

def resultValue : Waiters.Result → Value
  | .ok => .string (lit "ok")
  | .timedOut => .string (lit "timed-out")

def resolve (cap : PromiseCapability) (result : Waiters.Result) : Program Unit := do
  let _ ← call (.object cap.resolve) .undefined [resultValue result]

/-- Only the owner agent may invoke the resolver. Waking another agent and
publishing a cross-agent job both happen in the shared NotifyWaiter step. -/
def notifyWaiter (k : Waiters.Key) (w : Waiters.Record) : Program Unit := do
  match ← issue (.notify k w) with
  | .wake | .enqueue .. => return ()
  | .resolve cap result => resolve cap result

def resolveInAgentJob (target : Nat) (cap : PromiseCapability) (result : Waiters.Result) :
    Program Unit := do
  unless (← agentSignifier) = target do return ← required none
  resolve cap result

/-- The shared queue holds target-agent capabilities as opaque references.
GetFunctionRealm is checked in the owner heap, where the resolving builtin's
immutable [[Realm]] is available. No notifier reads a foreign object index.
The host may select any pending generic job for that agent. -/
inductive RunResolveInAgentJob (δ : Dispatch) :
    Heap → PromiseCapability → Waiters.Result → Heap → Prop where
  | run (idle : h.contexts = [])
      (selected : Executes δ h (.waiter .dequeue) h₁ (.ok (cap,result)))
      (owner : h₁.objects cap.resolve = some cell) (realm : cell.realm = some r)
      (lookup : Runs δ h₁ (getFunctionRealm r cap.resolve) h₁ (.ok r))
      -- EnqueueResolveInAgentJob steps 2–4 and HostEnqueueGenericJob:
      -- the resolver's realm belongs to the agent executing the job.
      (target : r.agentSignifier = δ.host.agentSignifier)
      -- Agents own their execution contexts exclusively (sec-agents).
      (localStack : ∀ ctx : ExecutionContext, ctx ∈ stack → ctx.realm.agentSignifier = δ.host.agentSignifier)
      (execute : Runs δ {h₁ with contexts := {realm := r} :: stack}
        (resolveInAgentJob δ.host.agentSignifier cap result) h₂ (.ok ())) :
      RunResolveInAgentJob δ h cap result {h₂ with contexts := []}

def enqueueAtomicsWaitAsyncTimeoutJob (r : Realm) (k : Waiters.Key)
    (w : Waiters.Record) : Program Unit := do
  let some deadline := w.timeoutTime | required none
  let now ← Program.issue .now
  let delay := deadline.toNumber.subtract (Number.ofInt now.val)
  Program.issue (.enqueueWaitTimeout r k w delay)

def timeoutJob (k : Waiters.Key) (w : Waiters.Record) : Program Unit := do
  issue (.enter k)
  if ← issue (.contains k w) then
    let now ← Program.issue .now
    let expired ← issue (.expire k w now.val)
    notifyWaiter k expired
  issue (.leave k)

/-- The host measures elapsed duration independently of a possibly non-monotone
UTC clock. The job's own deadline assertion is checked only for a live waiter.
Generic and timeout jobs carry no Promise-job FIFO ordering requirement. -/
inductive RunTimeoutJob (δ : Dispatch) :
    Heap → ScheduledWaitTimeout → Waiters.Time → Heap → Prop where
  | run (idle : h.contexts = []) (pending : h.waitTimeouts = left ++ job :: right)
      (ready : Waiters.Time.atLeast elapsed job.delay)
      -- HostEnqueueTimeoutJob runs in the agent signified by the
      -- captured realm. Other prepared contexts belong there as well
      -- (sec-agents), even if the waiter has already been removed.
      (target : job.realm.agentSignifier = δ.host.agentSignifier)
      (localStack : ∀ ctx : ExecutionContext, ctx ∈ stack → ctx.realm.agentSignifier = δ.host.agentSignifier)
      (execute : Runs δ {h with
          contexts := {realm := job.realm} :: stack
          waitTimeouts := left ++ right}
        (timeoutJob job.key job.record) h₁ (.ok ())) :
      RunTimeoutJob δ h job elapsed {h₁ with contexts := []}

inductive Destination where
  | blocking
  | promise (cap : PromiseCapability) (obj : ObjectId)

def Destination.capability : Destination → Option PromiseCapability
  | .blocking => none
  | .promise cap _ => some cap

def newDestination (r : Realm) : Mode → Program Destination
  | .sync => return .blocking
  | .«async» => do
    let cap ← newPromiseCapability r (.object r.promiseConstructor)
    return .promise cap (← ordinaryObjectCreate (some r.objectProto))

def returnObject (obj : ObjectId) (isAsync : Bool) (value : Value) : Program Value := do
  createDataPropertyOrThrow obj (key "async") (.boolean isAsync)
  createDataPropertyOrThrow obj (key "value") value
  return .object obj

def immediate (k : Waiters.Key) (dest : Destination) (value : Value) : Program Value := do
  issue (.leave k)
  match dest with
  | .blocking => return value
  | .promise _ obj => returnObject obj false value

def waitInSection (r : Realm) (k : Waiters.Key) (dest : Destination)
    (timeout : Option Nat) (expectedValue witness : Value) : Program Value := do
  if expectedValue ≠ witness then
    return ← immediate k dest (.string (lit "not-equal"))
  if let .promise .. := dest then
    if timeout = some 0 then return ← immediate k dest (resultValue .timedOut)
  let me ← agentSignifier
  let now ← Program.issue .now
  let padding ← Program.issue .waitPadding
  let deadline ← required (Waiters.timeoutTime now.val timeout padding)
  let w : Waiters.Record := ⟨me,dest.capability,deadline,.ok⟩
  issue (.add k w)
  match dest with
  | .blocking =>
    issue (.suspend k w)
    -- In this revision SuspendThisAgent re-enters without changing [[Result]]
    -- or removing a timed-out record. Only the async timeout job does so.
    let result ← Program.issue (.resumeWait k w)
    issue (.leave k)
    return resultValue result
  | .promise cap obj =>
    if deadline.isSome then enqueueAtomicsWaitAsyncTimeoutJob r k w
    issue (.leave k)
    returnObject obj true (.object cap.promise)

end AtomicWait

def doWait (r : Realm) (mode : AtomicWait.Mode) (ta index value timeout : Value) :
    Program Value := do
  let w ← validateIntegerTypedArray ta true
  let buffer := w.view.buffer
  unless (← bufferSlots buffer).isShared do return ← .raise .typeError
  let byteIndex ← validateAtomicAccess r w index
  let element := typedArrayElementType w.view
  let expected ← AtomicWait.expected r element value
  let duration := AtomicWait.realTimeout (← interpret (toNumber r.options timeout))
  if mode = .sync then
    unless ← agentCanSuspend do return ← .raise .typeError
  let some (.shared block capacity) := (← bufferSlots buffer).data | required none
  let k ← required (Waiters.getWaiterList block capacity byteIndex)
  let dest ← AtomicWait.newDestination r mode
  AtomicWait.issue (.enter k)
  let witness ← getValueFromBuffer buffer byteIndex element true .sc
  AtomicWait.waitInSection r k dest duration expected (typedValue witness)

def atomicWait (r : Realm) (args : List Value) : Program Value :=
  doWait r .sync (argument args 0) (argument args 1) (argument args 2) (argument args 3)

def atomicWaitAsync (r : Realm) (args : List Value) : Program Value :=
  doWait r .«async» (argument args 0) (argument args 1) (argument args 2) (argument args 3)

def atomicNotify (r : Realm) (args : List Value) : Program Value := do
  let w ← validateIntegerTypedArray (argument args 0) true
  let byteIndex ← validateAtomicAccess r w (argument args 1)
  let n ← AtomicWait.count r (argument args 2)
  let some (.shared block capacity) := (← bufferSlots w.view.buffer).data
    | return .number .zero
  let k ← required (Waiters.getWaiterList block capacity byteIndex)
  AtomicWait.issue (.enter k)
  let waiters ← AtomicWait.issue (.removeMany k n)
  for waiter in waiters do AtomicWait.notifyWaiter k waiter
  AtomicWait.issue (.leave k)
  return .number (.ofInt waiters.length)

end Ecma262.Runtime
