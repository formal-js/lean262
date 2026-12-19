module

public import Ecma262.Runtime.StackConstructors.Methods
public import Ecma262.Runtime.SimpleAudit.Suspension

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StackConstructors.Async
open Interfaces (prepareAwait await_capture_then)

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {r : Realm} {δ : Dispatch} {h mid final : Heap} {o fn : ObjectId}
  {s : DisposableSlots} {c : Cell} {x : Value} {index : Nat}

/-- The actual asynchronous body passed to AsyncFunctionStart, including
the conversion from an abrupt method result to a throw completion. -/
def task (r : Realm) (recv : Value) := completed r do
  let result ← disposableMethod r true .dispose recv [] (some (await r))
  return .returnValue result

theorem start {recv : Value} {cap : PromiseCapability} {ctx : ExecutionContext}
    (capability : Runs δ h (newIntrinsicCapability r) mid (.ok cap))
    (active : mid.contexts.head? = some ctx)
    (execution : AsyncRun δ mid ctx cap (task r recv) final) :
    Runs δ h (action r true .dispose recv args) final (.ok (.object cap.promise)) := by
  apply Runs.bind_normal capability
  refine .step .contexts ?_
  simp only [Program.bind,Bind.bind,active]
  exact .step .resolve (.startAsync execution .done)

/-- A cursor is just the remaining for-loop in DisposeResources. Its
list is in disposal order. Both await flags have to survive suspension. -/
abbrev State := Bool × Bool × Completion

private def update (r : Realm) (s : State) : Outcome Value → Program (ForInStep State)
  | .error e => do
    let result ← disposalError r s.2.2 (← thrownValue r e)
    return .yield (s.1,s.2.1,result)
  | _ => .done (.yield s)

private def step (r : Realm) (item : DisposableResource) (s : State) :
    Program (ForInStep State) :=
  let perform := fun flag =>
    match item.method with
    | none => Program.done (ForInStep.yield (true,s.2))
    | some fn =>
      let recv := (item.value.map Value.object).getD .undefined
      (call (.object fn) recv).capture.bind fun answer =>
        match answer with
        | .ok v =>
          if item.asyncDispose then
            (await r v).capture.bind (update r (flag,true,s.2.2))
          else update r (flag,s.2) answer
        | _ => update r (flag,s.2) answer
  if !item.asyncDispose && s.1 && !s.2.1 then
    (await r .undefined).bind (fun _ => perform false)
  else perform s.1

private def finish (r : Realm) (s : State) : Statement :=
  if s.1 && !s.2.1 then
    (await r .undefined).bind fun _ => .done s.2.2
  else .done s.2.2

def cursor (r : Realm) (xs : List DisposableResource) (s : State) :=
  (forIn xs s (step r)).bind (finish r)

theorem initial (r : Realm) (xs : List DisposableResource) (pending : Completion) :
    disposeResources r xs pending (some (await r)) =
      cursor r xs.reverse (false,false,pending) := rfl

def resume (r : Realm) (xs : List DisposableResource) (s : State) : Outcome Value → Statement
  | .ok _ => cursor r xs s
  | .error e => do
    let result ← disposalError r s.2.2 (← thrownValue r e)
    cursor r xs (s.1,s.2.1,result)

def resource (value : Option ObjectId) (fn : ObjectId) : DisposableResource :=
  ⟨value,true,some fn,by simp⟩

def afterCall (r : Realm) (xs : List DisposableResource) (s : State) : Outcome Value → Statement
  | .ok v => (await r v).capture.bind (resume r xs (s.1,true,s.2.2))
  | .error e => resume r xs s (.error e)

/-- A synchronous throw continues immediately. A normal return leads
to Await and tracks that the await has now been performed, even if it
rejects. Both outcomes resume with the remaining older registrations. -/
theorem next (r : Realm) (xs : List DisposableResource) (s : State)
    (value : Option ObjectId) (fn : ObjectId) :
    cursor r (resource value fn :: xs) s =
    (call (.object fn) ((value.map Value.object).getD .undefined)).capture.bind
      (afterCall r xs s) := by
  simp only [cursor,List.forIn_cons,Bind.bind,Program.bind_assoc,step,resource,
    Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false,ite_true]
  congr 1
  funext answer
  cases answer
  · simp only [update,afterCall,resume,cursor,Bind.bind,Program.bind_assoc]
    rfl
  · simp only [afterCall,Program.bind_assoc]
    congr 1
    funext result
    cases result
    · simp only [update,resume,cursor,Bind.bind,Program.bind_assoc]
      rfl
    · rfl

def finishTask (r : Realm) (rest : Statement) :=
  completed r ((rest.bind deliver).bind (fun v => .done (.returnValue v)))

private theorem bind_finish (p : Program α) (k : Outcome α → Statement) :
    finishTask r (p.capture.bind k) = p.capture.bind (fun answer => finishTask r (k answer)) := by
  simp only [finishTask,completed,Bind.bind,Program.bind_assoc,Ecma262.Runtime.Program.capture_bind]

theorem suspend_next {xs : List DisposableResource} {state : State} {value : Option ObjectId}
    (called : Runs δ h (call (.object fn) ((value.map Value.object).getD .undefined)) mid (.ok x))
    (ready : Runs δ mid (prepareAwait r x) final (.ok index)) :
    Suspends δ h (finishTask r (cursor r (resource value fn :: xs) state)) final (.awaitAt index)
      (fun answer => finishTask r (resume r xs (state.1,true,state.2.2) answer)) := by
  rw [next,bind_finish]
  apply SimpleAudit.before called.capture
  rw [afterCall,bind_finish]
  exact await_capture_then ready _

def normal := Completion.normal (some .undefined)

/-- Mark the stack before calling the most recently registered
disposer. At suspension, the continuation retains all older resources,
including those to be visited if this disposer rejects. -/
theorem suspend {older : List DisposableResource} {value : Option ObjectId}
    (found : h.objects o = some c) (brand : c.stackSlots true = some s)
    (pending : s.disposed = false) (last : s.resources = older ++ [resource value fn])
    (called : Runs δ (mark h true o c s)
      (call (.object fn) ((value.map Value.object).getD .undefined)) mid (.ok x))
    (ready : Runs δ mid (prepareAwait r x) final (.ok index)) :
    Suspends δ h (task r (.object o)) final (.awaitAt index)
      (fun answer => finishTask r (resume r older.reverse (false,true,normal) answer)) := by
  refine .step (.read found) ?_
  simp only [Program.bind,brand,disposeStack,pending,Bool.false_eq_true,ite_false]
  refine .step (.write found) ?_
  change Suspends δ (mark h true o c s)
    (finishTask r (disposeResources r s.resources normal (some (await r)))) _ _ _
  rw [initial,last,List.reverse_append,List.reverse_singleton,List.singleton_append]
  exact suspend_next called ready

theorem rejection (r : Realm) (xs : List DisposableResource) (err : Value) :
    resume r xs (false,true,normal) (.error (.thrown err)) = cursor r xs (false,true,.throw err) :=
  rfl

theorem fulfillment (r : Realm) (xs : List DisposableResource) (result : Value)
    (pending : Completion) :
    resume r xs (false,true,pending) (.ok result) = cursor r xs (false,true,pending) :=
  rfl

def save (captured : Heap) (stack : ContextStack) (index : Nat)
    (waiting : ExecutionContext) (cap : PromiseCapability) (next : Outcome Value → Statement) :=
  {captured with contexts := stack, suspensions := fun j =>
    if j = index then some ⟨waiting,cap,next⟩ else captured.suspensions j}

/-- The builtin returns its promise at the first successful Await
suspension, with an exact resumption program stored under that index.
Settling the promise is a later responsibility of AsyncRun. -/
theorem parked {before captured : Heap} {cap : PromiseCapability}
    {ctx waiting : ExecutionContext} {older : List DisposableResource} {value : Option ObjectId}
    (capability : Runs δ before (newIntrinsicCapability r) h (.ok cap))
    (active : h.contexts.head? = some ctx)
    (found : h.objects o = some c) (brand : c.stackSlots true = some s)
    (pending : s.disposed = false) (last : s.resources = older ++ [resource value fn])
    (called : Runs δ (mark {h with contexts := ctx :: h.contexts} true o c s)
      (call (.object fn) ((value.map Value.object).getD .undefined)) mid (.ok x))
    (ready : Runs δ mid (prepareAwait r x) captured (.ok index))
    (top : captured.contexts = waiting :: h.contexts) (fresh : captured.suspensions index = none) :
    let next := fun answer => finishTask r (resume r older.reverse (false,true,normal) answer)
    let after := save captured h.contexts index waiting cap next
    Runs δ before (action r true .dispose (.object o) args) after (.ok (.object cap.promise)) ∧
    after.suspensions index = some ⟨waiting,cap,next⟩ := by
  intro next after
  refine ⟨start capability active (.wait ?_ top fresh),?_⟩
  · exact suspend found brand pending last called ready
  · exact ite_eq_left rfl

end Ecma262.Runtime.StackConstructors.Async
