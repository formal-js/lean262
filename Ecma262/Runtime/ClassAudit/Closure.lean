module

public import Ecma262.Runtime.ClassAudit.Source
public import Ecma262.Runtime.FunctionExecution

@[expose] public section

namespace Ecma262.Runtime.ClassAudit
open Grammar ScriptSyntax ReferenceRecords
open ArgumentAudit (followed_assoc followed_done)

variable {δ : Dispatch} {r : Realm} {home fn : ObjectId} {code : Node}
    {path : List Nat} {flags : SourceFlags} {slots : FunctionSlots} {opts : Options}

/-- The synthetic strict function for a field or static block has its
own this binding, the class environments, no parameters or source, and
the enclosing script's template root. -/
def synthetic (code : Node) (path : List Nat) (flags : SourceFlags)
    (ctx : ExecutionContext) (env : EnvId) (stack : ContextStack) : FunctionSlots :=
  { sourceFlags := flags, sourceText := [], params := emptyMethodParams, code,
    strict := true, thisMode := .strict, asynchronous := false, scope := env,
    privateEnv := ctx.privateEnv, origin := getActiveScriptOrModule stack,
    site := ⟨ctx.templateRoot,path⟩ }

def closure (δ : Dispatch) (home : ObjectId) (code : Node) (path : List Nat)
    (flags : SourceFlags) : Effect ObjectId :=
  followed current fun ctx =>
  followed (run δ (required ctx.lexical)) fun env =>
  followed current fun active =>
  followed (run δ (Program.issue .contexts)) fun stack =>
  let slots := synthetic code path flags {ctx with templateRoot := active.templateRoot} env stack
  followed (allocate {
    base := Ordinary.create (some ctx.realm.functionProto), realm := some active.realm,
    callable := true, flavor := .function slots}) fun fn =>
  followed (run δ (setFunctionLength fn (Number.ofInt (expectedArgumentCount emptyMethodParams)))) fun _ =>
  followed (objectSlot fn) fun cell =>
  followed (writeSlot fn {cell with homeObject := some home}) fun _ =>
  success fn

theorem run_closure :
    run δ (classElementClosure home code path flags) = closure δ home code path flags := by
  simp only [classElementClosure,ordinaryFunctionCreate,makeMethod,closure,Bind.bind,pure,run_bind,
    run_current,run_done,run_alloc,run_write,run_read,followed_assoc,followed_success]
  rfl

def initializer (δ : Dispatch) (r : Realm) (name : Key ⊕ PrivateName) (rhs : Syntax.Expr) :=
  match rhs.named r with
  | some f => run δ (f name)
  | none => evaluateValue δ r (rhs.eval r)

theorem run_initializer (name : Key ⊕ PrivateName) (rhs : Syntax.Expr) :
    run δ (evaluateClassFieldInitializer r name rhs) = initializer δ r name rhs := by
  unfold evaluateClassFieldInitializer initializer
  cases rhs.named r <;> first | rfl | exact run_eval _

def fieldCode (r : Realm) (ps : List Parameter) (name : Key ⊕ PrivateName) (rhs : Syntax.Expr) :
    FunctionCode :=
  ⟨ps,{run := do return .returnValue (← evaluateClassFieldInitializer r name rhs)}⟩

theorem compile_initializer
    (name : slots.fieldInitializerName = some keyName)
    (params : translateBody r (slots.config r) opts slots.params (0::slots.site.path) = .ok (.params ps))
    (body : translateBody r (slots.config r) opts slots.code (1::slots.site.path) = .ok (.expr rhs)) :
    compileFunction r slots opts = .ok (fieldCode r ps keyName rhs) := by
  simp only [compileFunction,compileFunctionData,name,params,body]
  rfl

/-- Field initializer evaluation skips declaration instantiation and
passes the exact property key or Private Name into NamedEvaluation. -/
theorem run_initializer_body (args : List Value)
    (name : slots.fieldInitializerName = some keyName) :
    run δ (evaluateFunctionBody r fn slots (fieldCode r ps keyName rhs) args) =
    initializer δ r keyName rhs := by
  simp only [evaluateFunctionBody,name,Option.isSome_some,ite_true,fieldCode,Bind.bind,pure,
    run_bind,run_initializer,run_done,followed_assoc,followed_success,followed_done]


theorem compile_static (noName : slots.fieldInitializerName = none)
    (strict : slots.strict = true) (kind : slots.code.symbol = some .ClassStaticBlockBody)
    (sync : slots.asynchronous = false)
    (params : translateBody r (slots.config r) opts slots.params (0::slots.site.path) = .ok (.params ps))
    (body : translateBody r (slots.config r) opts slots.code (1::slots.site.path) = .ok (.body b)) :
    compileFunction r slots opts = .ok ⟨ps,b.denote r⟩ := by
  simp only [compileFunction,compileFunctionData,noName,params,body,sync,kind]
  have yes : (slots.config r).strict = true := strict
  have legacy : withLegacySites (slots.config r) opts slots.code (1::slots.site.path) b = .ok b := by
    simp [withLegacySites,yes]
  change Except.map (fun c : FunctionCodeData => c.denote r)
    (Except.map (FunctionCodeData.mk ps)
      (withLegacySites (slots.config r) opts slots.code (1::slots.site.path) b)) = .ok ⟨ps,b.denote r⟩
  rw [legacy]
  rfl

def finishBlock : Completion → Effect Value
  | .normal _ => success .undefined
  | .throw err => fun h final out => final = h ∧ out = .error (.thrown err)
  | _ => unavailable

def staticExecution (δ : Dispatch) (r : Realm) (instantiate : Program Unit)
    (body : Statement) : Effect Value :=
  followed (run δ instantiate) fun _ =>
  followed (ArgumentAudit.inspect (run δ body) (LoopAudit.reify r)) fun result =>
  followed current fun ctx =>
  followed (run δ (required ctx.lexical)) fun env =>
  followed (run δ (resourcesOf env)) fun resources =>
  followed (run δ (disposeResources r resources result)) finishBlock

theorem run_block (instantiate : Program Unit) (stmt : Statement) :
    run δ (evaluateClassStaticBlockBody r instantiate stmt) = staticExecution δ r instantiate stmt := by
  simp only [evaluateClassStaticBlockBody,staticExecution,Bind.bind,pure,run_bind,run_current,
    LoopAudit.run_completed]
  iterate 6 (congr 1; funext x)
  cases x <;> first | exact run_done _ | exact run_missing | skip
  funext h final out
  apply propext
  constructor
  · intro ok; cases ok; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .done

theorem run_static_body (args : List Value) (compiled : FunctionCode)
    (noName : slots.fieldInitializerName = none)
    (kind : slots.code.symbol = some .ClassStaticBlockBody) :
    run δ (evaluateFunctionBody r fn slots compiled args) = staticExecution δ r
      (functionDeclarationInstantiation r fn slots compiled []) compiled.body.run := by
  simp only [evaluateFunctionBody,noName,kind,Option.isSome_none,Bool.false_eq_true,ite_false]
  exact run_block _ _

end Ecma262.Runtime.ClassAudit
