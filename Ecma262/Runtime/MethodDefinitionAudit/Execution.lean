module

public import Ecma262.Runtime.MethodDefinitionAudit.Compiler
public import Ecma262.Runtime.ClassAudit.Elements

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.MethodDefinitionAudit
open Grammar ReferenceRecords
open ObjectLiteralAudit (create setup)
open ClassDefinition
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {δ : Dispatch} {k : Kind} {tree : OrdinaryFunctionSyntax} {name : MethodName}
    {home : ObjectId} {enumerable : Bool}

def Kind.evaluate (k : Kind) (tree : OrdinaryFunctionSyntax) (name : MethodName)
    (home : ObjectId) (enumerable : Bool) : Program MethodResult :=
  match k.standard with
  | some op => methodDefinitionEvaluation tree name op home enumerable
  | none => generatorMethodDefinitionEvaluation tree name home enumerable

def Kind.privateResult (fn : ObjectId) : Kind → PrivateMethod
  | .getter => .accessor (some fn) none
  | .setter => .accessor none (some fn)
  | _ => .method (.object fn)

def Kind.descriptor (k : Kind) (fn : ObjectId) (enumerable : Bool) : Descriptor :=
  {k.family.descriptor fn with enumerable := some enumerable}

def install (k : Kind) (home : ObjectId) (key : Key ⊕ PrivateName) (fn : ObjectId)
    (enumerable : Bool) : Program MethodResult := do
  match key with
  | .inr n => return some (n,k.privateResult fn)
  | .inl property =>
    definePropertyOrThrow home property (k.descriptor fn enumerable)
    return none

/-- The property name runs first, even for generators and accessors.
Only the context afterwards supplies the environments and realm. -/
def instantiate (k : Kind) (tree : OrdinaryFunctionSyntax) (name : MethodName)
    (home : ObjectId) (enumerable : Bool) : Program MethodResult := do
  let key ← name.evaluate
  let ctx ← currentContext
  let env ← required ctx.lexical
  let fn ← create k.family tree ctx env
  makeMethod fn home
  setFunctionName fn key k.family.pre
  setup k.family tree ctx fn
  install k home key fn enumerable

theorem evaluation : k.evaluate tree name home enumerable = instantiate k tree name home enumerable := by
  cases k
  all_goals
    simp only [Kind.evaluate,Kind.standard,methodDefinitionEvaluation,generatorMethodDefinitionEvaluation,
      defineMethod,createMethodClosure,installDataMethod,installAccessorMethod,Bind.bind,
      Program.bind_assoc,pure,nameGeneratorClosure,instantiate,setup,Kind.family,Ecma262.Runtime.Program.done_bind,
      defineMethodProperty]
    congr 1

/-- Public properties use DefinePropertyOrThrow. An unsuccessful
[[DefineOwnProperty]] becomes a TypeError. Private names are deferred
to class collection and no public definition is attempted. -/
def publication (δ : Dispatch) (k : Kind) (home : ObjectId) (key : Key ⊕ PrivateName)
    (fn : ObjectId) (enumerable : Bool) : Effect MethodResult :=
  match key with
  | .inr n => success (some (n,k.privateResult fn))
  | .inl prop =>
    followed (method δ home (.defineOwn prop (k.descriptor fn enumerable))) fun ok =>
      if ok then success none else ReferenceRecords.failure .typeError

theorem run_install (key : Key ⊕ PrivateName) (fn : ObjectId) :
    run δ (install k home key fn enumerable) = publication δ k home key fn enumerable := by
  cases key with
  | inr => exact run_done _
  | inl property =>
    simp only [install,publication,definePropertyOrThrow,checkSuccess,Bind.bind,
      Program.bind_assoc,run_bind,run_invoke]
    congr 1
    funext ok
    cases ok <;> rw [← run_bind]
    · exact run_raise _
    · exact run_done _

def prepared (δ : Dispatch) (k : Kind) (tree : OrdinaryFunctionSyntax) (home : ObjectId)
    (enumerable : Bool) (key : Key ⊕ PrivateName) (ctx : ExecutionContext) (env : EnvId) :
    Effect MethodResult :=
  followed (run δ (create k.family tree ctx env)) fun fn =>
  followed (run δ (makeMethod fn home)) fun _ =>
  followed (run δ (setFunctionName fn key k.family.pre)) fun _ =>
  followed (run δ (setup k.family tree ctx fn)) fun _ =>
    publication δ k home key fn enumerable

def effect (δ : Dispatch) (k : Kind) (tree : OrdinaryFunctionSyntax) (name : MethodName)
    (home : ObjectId) (enumerable : Bool) : Effect MethodResult :=
  followed (run δ name.evaluate) fun key h final out =>
    ∃ ctx env, h.contexts.head? = some ctx ∧ ctx.lexical = some env ∧
      prepared δ k tree home enumerable key ctx env h final out

theorem run_evaluation :
    run δ (k.evaluate tree name home enumerable) = effect δ k tree name home enumerable := by
  rw [evaluation]
  simp only [instantiate,Bind.bind,effect]
  rw [run_bind]
  congr 1
  funext key h final out
  apply propext
  change Runs δ _ _ _ _ ↔ _
  rw [EnvironmentRecords.context_iff]
  apply exists_congr
  intro ctx
  simp only [EnvironmentRecords.required_iff]
  rw [← exists_and_left]
  apply exists_congr
  intro env
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  change run δ _ _ _ _ ↔ _
  simp only [run_bind,run_install,prepared]

theorem run_class (key : IR.MethodKey) (r : Realm) :
    run δ (classElementEvaluation ((k.member tree key).denote r) home flags) =
      followed (effect δ k tree (key.denote r) home false) fun answer =>
        success (.ofMethod answer) := by
  rw [ClassAudit.run_element,← run_evaluation]
  cases k <;> rfl

theorem run_object (property : LiteralName) :
    run δ (k.family.implementation tree property home) =
      ObjectLiteralAudit.methodEffect δ k.family tree property home :=
  ObjectLiteralAudit.run_method

/-- A computed name uses GetValue and ToPropertyKey before the closure
is allocated. Literal numeric names continue to use the runtime's choice
of spelling. -/
theorem run_computed (r : Realm) (expr : Evaluation) :
    run δ (MethodName.property (LiteralObjects.computedName r expr)).evaluate =
      followed (followed (evaluateValue δ r expr) (convert δ r)) fun key =>
        success (.inl key) := by
  simp only [MethodName.evaluate,Bind.bind,pure,run_bind,run_done,ObjectLiteralAudit.run_computed]

/-- A private declaration selects a unique local record by description.
Looking in an outer class would instead implement a private reference. -/
def selection (description : JSString) : Option PrivateEnv → Effect (Key ⊕ PrivateName)
  | some (.scope _ names) =>
    match names.filter (·.description == description) with
    | [n] => success (.inr n)
    | _ => unavailable
  | _ => unavailable

theorem run_private (description : JSString) :
    run δ (MethodName.privateIdentifier description).evaluate =
      fun h final out => ∃ ctx, h.contexts.head? = some ctx ∧
        selection description ctx.privateEnv h final out := by
  funext h final out
  apply propext
  simp only [run,MethodName.evaluate,Bind.bind,EnvironmentRecords.context_iff]
  apply exists_congr
  intro ctx
  apply and_congr_right
  intro _
  cases ctx.privateEnv with
  | none => exact iff_of_false EnvironmentRecords.no_required id
  | some env =>
    cases env with
    | root => exact iff_of_false EnvironmentRecords.no_required id
    | scope outer names =>
      simp only [selection]
      generalize names.filter (·.description == description) = matchesHere
      rcases matchesHere with _|⟨n,_|⟨n',ns⟩⟩
      · exact iff_of_false EnvironmentRecords.no_required id
      · exact EnvironmentRecords.finish_iff
      · exact iff_of_false EnvironmentRecords.no_required id

theorem run_home (fn home : ObjectId) :
    run δ (makeMethod fn home) =
      followed (objectSlot fn) fun cell => writeSlot fn {cell with homeObject := some home} := by
  simp only [makeMethod,Bind.bind,run_bind,run_read,run_write]

/-- Explicit constructor parents are the other use of DefineMethod.
No default function prototype or extra method property is installed. -/
def constructorMethod (δ : Dispatch) (tree : OrdinaryFunctionSyntax) (name : MethodName)
    (home parent : ObjectId) : Effect DefinedMethod :=
  followed (run δ name.evaluate) fun key h final out =>
    ∃ ctx env, h.contexts.head? = some ctx ∧ ctx.lexical = some env ∧
      (followed (run δ (ordinaryFunctionCreate parent tree.source tree.params tree.body
          tree.strict false env ctx.privateEnv false (some tree.path) tree.sourceFlags)) fun fn =>
        followed (run δ (makeMethod fn home)) fun _ =>
        success ⟨key,fn⟩) h final out

theorem run_constructor (parent : ObjectId) :
    run δ (defineMethod tree name home (some parent)) =
      constructorMethod δ tree name home parent := by
  unfold defineMethod createMethodClosure constructorMethod
  simp only [Bind.bind]
  rw [run_bind]
  congr 1
  funext key h final out
  apply propext
  change Runs δ _ _ _ _ ↔ _
  rw [EnvironmentRecords.context_iff]
  apply exists_congr
  intro ctx
  simp only [EnvironmentRecords.required_iff]
  rw [← exists_and_left]
  apply exists_congr
  intro env
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  change run δ _ _ _ _ ↔ _
  simp only [run_bind,pure,run_done,Option.getD_some]

end Ecma262.Runtime.MethodDefinitionAudit
