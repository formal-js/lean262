module

public import Ecma262.Runtime.ClassAudit.Closure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.StaticSeries.Resources.Disposal
open ReferenceRecords ArgumentAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
variable {r : Realm} {δ : Dispatch} {op : Option AwaitOp}

private abbrev State := Bool × Bool × Completion

private def record (r : Realm) (needs awaited : Bool) (out : Completion) :
    Outcome Value → Program (ForInStep State)
  | .error err => do
    let c ← disposalError r out (← thrownValue r err)
    return .yield (needs,awaited,c)
  | _ => .done (.yield (needs,awaited,out))

private def step (r : Realm) (op : Option AwaitOp) (res : DisposableResource) (s : State) :
    Program (ForInStep State) :=
  let use := fun needs =>
    match res.method with
    | none => Program.done (ForInStep.yield (true,s.2))
    | some fn =>
      let receiver := (res.value.map Value.object).getD .undefined
      (call (.object fn) receiver).capture.bind fun answer =>
        match answer with
        | .ok v =>
          if res.asyncDispose then
            (awaitValue op v).capture.bind (record r needs true s.2.2)
          else record r needs s.2.1 s.2.2 answer
        | _ => record r needs s.2.1 s.2.2 answer
  if !res.asyncDispose && s.1 && !s.2.1 then
    (awaitValue op .undefined).bind (fun _ => use false)
  else use s.1

private def finish (op : Option AwaitOp) (s : State) : Statement :=
  if s.1 && !s.2.1 then
    (awaitValue op .undefined).bind fun _ => .done s.2.2
  else .done s.2.2

private def loop (r : Realm) (op : Option AwaitOp) (xs : List DisposableResource) (s : State) :=
  (forIn xs s (step r op)).bind (finish op)

private theorem implementation (xs : List DisposableResource) (out : Completion) :
    disposeResources r xs out op = loop r op xs.reverse (false,false,out) := by
  rfl

/-- The new error takes precedence. The old abrupt completion is put
in the second property only when it was itself a throw. -/
def replace (δ : Dispatch) (r : Realm) (out : Completion) (err : Value) :
    Effect Completion :=
  match out with
  | .throw previous =>
    followed (allocate (errorCell (r.errorProto .suppressed))) fun obj =>
    followed (run δ (createNonEnumerableDataPropertyOrThrow obj (key "error") err)) fun _ =>
    followed (run δ (createNonEnumerableDataPropertyOrThrow obj (key "suppressed") previous)) fun _ =>
    success (.throw (.object obj))
  | _ => success (.throw err)

theorem run_replace (out : Completion) (err : Value) :
    run δ (disposalError r out err) = replace δ r out err := by
  cases out <;> try exact run_done _
  simp only [disposalError,installSuppressed,Bind.bind,pure,Program.bind_assoc,run_bind,run_alloc,
    run_done,replace]

/-- One failed call or await does not skip earlier registrations. -/
def resume (δ : Dispatch) (r : Realm) (out : Completion)
    (next : Completion → Effect Completion) : Outcome Value → Effect Completion
  | .ok _ => next out
  | .error e =>
    followed (run δ (thrownValue r e)) fun err =>
      followed (replace δ r out err) next

/-- The list argument is in disposal order. The marker for a nullish
asynchronous resource forces an await before the next synchronous
disposer or at the end, unless an actual await has already occurred. -/
def walk (δ : Dispatch) (r : Realm) (op : Option AwaitOp) :
    List DisposableResource → Bool → Bool → Completion → Effect Completion
  | [],needs,awaited,out =>
    if needs && !awaited then
      followed (run δ (awaitValue op .undefined)) (fun _ => success out)
    else success out
  | res::xs,needs,awaited,out =>
    let visit := fun needs =>
      match res.method with
      | none => walk δ r op xs true awaited out
      | some fn =>
        let receiver := (res.value.map Value.object).getD .undefined
        inspect (dispatchCall δ (.object fn) receiver []) fun answer =>
          match answer with
          | .ok v =>
            if res.asyncDispose then
              inspect (run δ (awaitValue op v)) (resume δ r out (walk δ r op xs needs true))
            else walk δ r op xs needs awaited out
          | .error e => resume δ r out (walk δ r op xs needs awaited) (.error e)
    if !res.asyncDispose && needs && !awaited then
      followed (run δ (awaitValue op .undefined)) fun _ => visit false
    else visit needs

private def nextStep (r : Realm) (op : Option AwaitOp) (xs : List DisposableResource) :
    ForInStep State → Statement
  | .done s => finish op s
  | .yield s => loop r op xs s

private theorem cons (x : DisposableResource) (xs : List DisposableResource) (s : State) :
    loop r op (x::xs) s = (step r op x s).bind (nextStep r op xs) := by
  simp only [loop,List.forIn_cons,Bind.bind,Program.bind_assoc]
  congr 1
  funext rep
  cases rep <;> rfl

private theorem apply_record (xs : List DisposableResource)
    (ih : ∀ needs awaited out, run δ (loop r op xs (needs,awaited,out)) = walk δ r op xs needs awaited out)
    (needs awaited : Bool) (out : Completion) (answer : Outcome Value) :
    run δ ((record r needs awaited out answer).bind (nextStep r op xs)) =
      resume δ r out (walk δ r op xs needs awaited) answer := by
  cases answer
  · simp only [record,Bind.bind,pure,Program.bind_assoc,run_bind,run_replace,resume]
    congr 1
    funext err
    congr 1
    funext c
    rw [run_done,followed_success]
    exact ih needs awaited c
  · exact ih needs awaited out

private theorem run_loop (xs : List DisposableResource) (needs awaited : Bool) (out : Completion) :
    run δ (loop r op xs (needs,awaited,out)) = walk δ r op xs needs awaited out := by
  induction xs generalizing needs awaited out with
  | nil =>
    change run δ (finish op _) = _
    simp only [finish,walk,run_if,run_done,run_bind]
  | cons x xs ih =>
    rw [cons,walk]
    unfold step
    simp only
    split
    all_goals
      try
        rw [Program.bind_assoc,run_bind]
        congr 1
        funext ignored
      cases meth : x.method
      · exact ih true awaited out
      simp only [Program.bind_assoc,run_inspect,run_call]
      congr 1
      funext answer
      cases answer
      · exact apply_record xs ih _ _ _ _
      · simp only
        split
        · rw [Program.bind_assoc,run_inspect]
          congr 1
          funext result
          exact apply_record xs ih _ _ _ _
        · exact ih _ _ _

theorem dispose (stack : List DisposableResource) (out : Completion) :
    run δ (disposeResources r stack out op) = walk δ r op stack.reverse false false out := by
  rw [implementation,run_loop]


/-- The synthetic function disposes the actual stack retrieved after
running the body, including when it has completed abruptly. -/
theorem static (instantiate : Program Unit) (body : Statement) :
    ClassAudit.staticExecution δ r instantiate body =
      (followed (run δ instantiate) fun _ =>
       followed (inspect (run δ body) (LoopAudit.reify r)) fun result =>
       followed ClassAudit.current fun ctx =>
       followed (run δ (required ctx.lexical)) fun env =>
       followed (run δ (resourcesOf env)) fun resources =>
       followed (walk δ r none resources.reverse false false result) ClassAudit.finishBlock) := by
  simp only [ClassAudit.staticExecution,dispose]

end Ecma262.Runtime.ExpressionCoverage.StaticSeries.Resources.Disposal
