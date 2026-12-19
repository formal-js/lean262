module

public import Ecma262.Runtime.ComparisonAudit.Prototype

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ComparisonAudit
open ReferenceRecords

variable {δ : Dispatch} {r : Realm}

def handler : Value → Effect (Option ObjectId)
  | .null | .undefined => success none
  | .object id => followed (objectSlot id) fun cell =>
      if cell.callable then success (some id) else failure .typeError
  | _ => failure .typeError

theorem run_handler (o : ObjectId) (k : Key) :
    run δ (getMethod r (.object o) k) =
      followed (method δ o (.get k (.object o))) handler := by
  simp only [getMethod,getV,Bind.bind,run_bind,run_object,objectFor,followed_success,run_invoke]
  congr 1
  funext v
  cases v <;> first | exact run_raise _ | exact run_done _ | skip
  simp only [handler,pure,run_bind,run_read,run_if,run_done,run_raise]

abbrev State := Value × Bool
abbrev Decision := State ⊕ Bool

def search (δ : Dispatch) (fn : ObjectId) : Value → Effect Decision
  | .object obj =>
    followed (method δ fn (.get (key "prototype") (.object fn))) fun v =>
    followed (expectObject v) fun proto =>
    followed (Chain δ proto obj) fun b => success (.inr b)
  | _ => success (.inr false)

def ordinary (δ : Dispatch) (fn : ObjectId) (v : Value) (cell : Cell) : Effect Decision :=
  match cell.flavor with
  | .bound target _ _ => success (.inl (.object target,true))
  | _ => search δ fn v

def fallback (δ : Dispatch) (fn v : Value) (consult : Bool) : Effect Decision :=
  followed (slot Cell.callable fn) fun callable =>
    if callable then
      followed (expectObject fn) fun o =>
      followed (objectSlot o) (ordinary δ o v)
    else if consult then failure .typeError else success (.inr false)

def consult (δ : Dispatch) (r : Realm) (v : Value) (o : ObjectId) : Effect Decision :=
  followed (followed (method δ o (.get (.sym r.hasInstanceSymbol) (.object o))) handler)
    fun hook => match hook with
    | none => fallback δ (.object o) v true
    | some fn =>
      followed (dispatchCall δ (.object fn) (.object o) [v]) fun answer =>
        success (.inr (answer.toBoolean r.options.web))

def inspect (δ : Dispatch) (r : Realm) (v : Value) : State → Effect Decision
  | (fn,false) => fallback δ fn v false
  | (.object o,true) => consult δ r v o
  | (_,true) => failure .typeError

/-- Factor the continuation of the runtime's two tests. The equality
to the actual loop body below is definitional. -/
private def rest (current v : Value) (custom : Bool) : Program Decision := do
  unless ← isCallable current do
    if custom then return ← .raise .typeError
    return .inr false
  let fn ← requireObject current
  if let .bound target _ _ := (← read fn).flavor then return .inl (.object target,true)
  let .object obj := v | return .inr false
  let proto ← requireObject (← Runtime.get fn (key "prototype"))
  return .inr (← prototypeContains obj proto)

private def body (r : Realm) (v : Value) : State → Program Decision :=
  fun (fn, custom) => do
    if custom then
      let _ ← requireObject fn
      if let some hook ← getMethod r fn (.sym r.hasInstanceSymbol) then
        let answer ← call (.object hook) fn [v]
        return .inr (answer.toBoolean r.options.web)
    rest fn v custom

theorem factored (fn v : Value) (custom : Bool) :
    instanceLoop r fn v custom = Program.repeatFrom (fn,custom) (body r v) := rfl

private theorem run_rest (fn v : Value) (custom : Bool) :
    run δ (rest fn v custom) = fallback δ fn v custom := by
  simp only [rest,fallback,Bind.bind,pure,run_bind,run_callable]
  congr 1
  funext callable
  cases callable
  · cases custom <;> first | exact run_raise _ | exact run_done _
  simp only [ite_true,run_bind,run_expect,run_read]
  congr 1
  funext o
  congr 1
  funext cell
  unfold ordinary
  cases cell.flavor <;> first | exact run_done _ | skip
  all_goals
    cases v <;> first | exact run_done _ | skip
    simp only [search,Runtime.get,run_bind,run_invoke,run_expect,run_chain,run_done]

private theorem run_body (r : Realm) (v : Value) (s : State) :
    run δ (body r v s) = inspect δ r v s := by
  rcases s with ⟨fn,_|_⟩
  · exact run_rest fn v false
  cases fn <;> try
    simp only [body,Bind.bind,ite_true,run_bind,run_expect,expectObject,followed_failure,inspect]
  simp only [followed_success,run_handler,consult]
  congr 1
  funext hook
  cases hook
  · exact run_rest _ _ _
  · simp only [pure,run_bind,run_call,run_done]


/-- Each continuation is a bound-function hop. Lookup of the new
handler uses the heap *after* the previous handler lookup. -/
inductive Instance (δ : Dispatch) (r : Realm) (v : Value) :
    State → Effect Bool where
  | abrupt (step : inspect δ r v s h f (.error err)) : Instance δ r v s h f (.error err)
  | result (step : inspect δ r v s h f (.ok (.inr b))) : Instance δ r v s h f (.ok b)
  | bound (step : inspect δ r v s h m (.ok (.inl (.object target,true))))
      (next : Instance δ r v (.object target,true) m f out) : Instance δ r v s h f out

private theorem only_target {v : Value} {s next : State} {h m : Heap}
    (hop : inspect δ r v s h m (.ok (.inl next))) :
    ∃ target, next = (.object target,true) := by
  have fallback_only : ∀ fn flag initial, fallback δ fn v flag initial m (.ok (.inl next)) →
      ∃ target, next = (.object target,true) := by
    intro fn flag initial step
    simp only [fallback,followed_ok] at step
    obtain ⟨_,callable,_,step⟩ := step
    split at step
    · simp only [followed_ok] at step
      obtain ⟨_,o,_,_,cell,_,step⟩ := step
      unfold ordinary at step
      generalize cell.flavor = flavor at step
      split at step
      · exact ⟨_,Sum.inl.inj (Except.ok.inj step.2)⟩
      · cases v <;> simp [search,followed_ok,success] at step
    · split at step <;> simp [ReferenceRecords.failure,success] at step
  rcases s with ⟨fn,_|_⟩
  · exact fallback_only _ _ _ hop
  cases fn <;> simp only [inspect,ReferenceRecords.failure,reduceCtorEq,and_false] at hop
  unfold consult at hop
  obtain ⟨mid,_|fn,_,k⟩ := followed_ok.mp hop
  · exact fallback_only _ _ _ k
  · simp [followed_ok,success] at k

theorem run_instance (fn v : Value) (custom : Bool) :
    run δ (instanceLoop r fn v custom) = Instance δ r v (fn,custom) := by
  funext h f out
  apply propext
  rw [factored,run,Conventions.repeat_iff]
  have eq {s : State} {x y : Heap} {z : Outcome Decision} :
      Runs δ x (body r v s) y z ↔ inspect δ r v s x y z := by
    change run δ _ _ _ _ ↔ _
    rw [run_body]
  constructor
  · intro steps
    refine EnvironmentRecords.iterate (fun x s y z => Instance δ r v s x y z)
      (fun stop => .result (eq.mp stop)) (fun thrown => .abrupt (eq.mp thrown)) ?_ steps
    intro x y z s next out more ih
    have step := eq.mp more
    obtain ⟨target,rfl⟩ := only_target step
    exact .bound step ih
  · intro derivation
    generalize (fn,custom) = st at derivation ⊢
    induction derivation with
    | abrupt step => exact .abrupt (eq.mpr step)
    | result step => exact .stop (eq.mpr step)
    | bound step _ ih => exact .more (eq.mpr step) ih

theorem run_instanceof (fn v : Value) :
    run δ (instanceOfOperator r v fn) = Instance δ r v (fn,true) := run_instance fn v true

theorem run_ordinary (fn v : Value) :
    run δ (ordinaryHasInstance r fn v) = Instance δ r v (fn,false) := run_instance fn v false

end Ecma262.Runtime.ComparisonAudit
