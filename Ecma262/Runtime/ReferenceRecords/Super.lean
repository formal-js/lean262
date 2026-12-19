module

public import Ecma262.Runtime.ReferenceRecords.Calls

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ReferenceRecords

variable {δ : Dispatch} {r : Realm} {h final : Heap}

def withFunction (next : EnvId → FunctionEnv → Effect α) : Effect α := fun h final out =>
  ∃ i f, EnvironmentRecords.CurrentThis h i (.function f) ∧ next i f h final out

private theorem seek (k : EnvId × Environment → Program α) (next : EnvId → FunctionEnv → Effect α)
    (shape : ∀ i e, run δ (k (i,e)) =
      match e with | .function f => next i f | _ => unavailable) :
    run δ (Program.bind getThisEnvironment k) = withFunction next := by
  funext h final out
  apply propext
  rw [run,EnvironmentRecords.this_bind_iff,withFunction]
  constructor
  · rintro ⟨i,e,ctx,rest⟩
    change run δ _ _ _ _ at rest
    rw [shape] at rest
    cases e <;> first | exact ⟨_,_,ctx,rest⟩ | exact False.elim rest
  · rintro ⟨i,f,ctx,rest⟩
    refine ⟨i,.function f,ctx,?_⟩
    change run δ _ _ _ _
    rw [shape]; exact rest

def prototype (δ : Dispatch) (obj : ObjectId) : Effect Value :=
  followed (method δ obj .getProto) fun proto => success (protoValue proto)

def superBase (δ : Dispatch) (f : FunctionEnv) : Effect Value :=
  followed (objectSlot f.functionObject) fun cell =>
    match cell.homeObject with
    | some home => prototype δ home
    | none => success .undefined

theorem run_superBase (f : FunctionEnv) : run δ (getSuperBase f) = superBase δ f := by
  simp only [getSuperBase,superBase,Bind.bind,pure,run_bind,run_read]
  congr 1
  funext cell
  cases cell.homeObject <;> simp only [prototype,run_bind,run_invoke,run_done]

theorem run_superConstructor :
    run δ getSuperConstructor = withFunction fun _ f => prototype δ f.functionObject := by
  unfold getSuperConstructor
  apply seek
  intro i e
  cases e <;> first | exact run_missing | skip
  simp only [prototype,Bind.bind,pure,run_bind,run_invoke,run_done]

def superReference (δ : Dispatch) (actual raw : Value) (strict : Bool) : Effect Reference :=
  withFunction fun _ f =>
    followed (superBase δ f) fun base =>
    success ⟨.property base (.inl raw) (some actual),strict⟩

theorem run_superReference (actual raw : Value) (strict : Bool) :
    run δ (makeSuperPropertyReference actual raw strict) = superReference δ actual raw strict := by
  unfold makeSuperPropertyReference superReference
  apply seek
  intro i e
  cases e <;> first | exact run_missing | skip
  simp only [Bind.bind,pure,run_bind,run_superBase,run_done]

def thisBinding (δ : Dispatch) : Effect Value := fun h final out =>
  ∃ i e, EnvironmentRecords.CurrentThis h i e ∧ Runs δ h (getThisBinding e) final out

theorem run_this : run δ resolveThisBinding = thisBinding δ := by
  funext h final out
  exact propext EnvironmentRecords.resolve_this_iff

/-- GetThisBinding can fail before any key side effect. Super-base
resolution happens *after* evaluating that key, on its resulting heap. -/
theorem run_superProperty (expr : Evaluation) (strict : Bool) :
    run δ (superProperty r expr strict) =
      followed (thisBinding δ) fun actual =>
      followed (evaluateValue δ r expr) fun raw =>
        superReference δ actual raw strict := by
  simp only [superProperty,Bind.bind,run_bind,run_this,run_eval,run_superReference]

def newTarget : Effect Value := fun h final out =>
  ∃ i f, EnvironmentRecords.CurrentThis h i (.function f) ∧ final = h ∧
    out = .ok ((f.newTarget.map Value.object).getD .undefined)

theorem run_target : run δ getNewTarget = newTarget := by
  funext h final out
  exact propext EnvironmentRecords.new_target_iff

def initializeThis (δ : Dispatch) (r : Realm) (obj : ObjectId) : Effect Value :=
  withFunction fun i f =>
    followed (run δ (bindThisValue i (.object obj))) fun _ =>
    followed (run δ (initializeInstanceElements r obj f.functionObject)) fun _ =>
      success (.object obj)

private def afterConstruct (r : Realm) (obj : ObjectId) : Program Value := do
  let (i,.function f) ← getThisEnvironment | required none
  let _ ← bindThisValue i (.object obj)
  initializeInstanceElements r obj f.functionObject
  return .object obj

private theorem initialized (obj : ObjectId) :
    run δ (afterConstruct r obj) = initializeThis δ r obj := by
  unfold afterConstruct initializeThis
  apply seek
  intro i e
  cases e <;> first | exact run_missing | skip
  simp only [Bind.bind,pure,run_bind,run_done]

def fromTarget (δ : Dispatch) (r : Realm) (args : Arguments) : Value → Effect Value
  | .object nt =>
    followed (withFunction fun _ f => prototype δ f.functionObject) fun ctor =>
    followed (run δ args) fun actual =>
    followed (slot Cell.constructor ctor) fun ok =>
      if ok then followed (invokeConstructor δ ctor actual (some nt)) (initializeThis δ r)
      else failure .typeError
  | _ => unavailable

theorem run_superCall (args : Arguments) :
    run δ (superCall r args) = followed newTarget (fromTarget δ r args) := by
  unfold superCall
  simp only [Bind.bind,run_bind,run_target]
  congr 1
  funext target
  cases target <;> first | exact run_missing | skip
  rename_i nt
  simp only [fromTarget,run_bind,run_superConstructor,run_constructor,
    run_if,run_raise,construct,run_invoke]
  congr 1
  funext ctor
  congr 1
  funext actual
  congr 1
  funext ok
  cases ok
  · rfl
  cases ctor <;> simp only [invokeConstructor,requireObject,run_done,run_raise,followed_failure,
    followed_success,ite_true] <;> first | rfl | skip
  congr 1
  funext obj
  rw [← initialized]
  simp only [afterConstruct,Bind.bind,pure,run_bind]
  rfl

end Ecma262.Runtime.ReferenceRecords
