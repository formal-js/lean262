import Ecma262.Runtime.IR.Statement
import Ecma262.Runtime.ClassElements

namespace Checks.ClassElements
open Ecma262 Ecma262.Runtime Ecma262.Grammar

variable {δ : Dispatch} {r : Realm} {h h₁ h₂ : Heap} {ctx : ExecutionContext} {env : EnvId}
  {home fn ctor parent nt obj : ObjectId} {name : Key ⊕ PrivateName} {keyEval : Program (Key ⊕ PrivateName)}
  {c pc : Cell} {path : List Nat} {body : Node} {args : List Value} {err : Abrupt}

theorem no_initializer (computed : Runs δ h keyEval h₁ (.ok name)) :
    Runs δ h (classFieldDefinitionEvaluation home keyEval none path) h₁ (.ok ⟨name,none⟩) := by
  apply Runs.bind_normal computed
  exact .done

theorem computed_key_throws (failed : Runs δ h keyEval h₁ (.error err)) (init : Option Node) :
    Runs δ h (classFieldDefinitionEvaluation home keyEval init path) h₁ (.error err) := by
  exact Runs.bind_abrupt failed

theorem initializer_named (rhs : Syntax.Expr) (make : (Key ⊕ PrivateName) → Program Value)
    (anon : rhs.named r = some make) :
    evaluateClassFieldInitializer r name rhs = make name := by
  simp [evaluateClassFieldInitializer,anon]

theorem initializer_value (rhs : Syntax.Expr) (noName : rhs.named r = none) :
    evaluateClassFieldInitializer r name rhs = evalValue r (rhs.eval r) := by
  simp [evaluateClassFieldInitializer,noName]

theorem initializer_get_value (s : JSString) (x : Syntax.Expr) (unnamed : x.named r = none)
    (unresolved : x.eval r = .done (.ref ⟨.unresolved s,true⟩)) :
    evaluateClassFieldInitializer r name x = .raise .referenceError := by
  rw [evaluateClassFieldInitializer,unnamed]
  change Program.bind (x.eval r) (getValue r) = _
  rw [unresolved]
  rfl

theorem initializer_late (computed : Runs δ h keyEval h₁ (.ok name))
    (made : Runs δ h₁ (classElementClosure home body path) h₂ (.ok fn))
    (live : h₂.objects fn = some c) (ordinary : c.flavor = .function slots) :
    let after := {c with flavor := Flavor.function {slots with fieldInitializerName := some name}}
    Runs δ h (classFieldDefinitionEvaluation home keyEval (some body) path)
      (h₂.set fn after) (.ok ⟨name,some fn⟩) := by
  intro after
  apply Runs.bind_normal computed
  apply Runs.bind_normal made
  refine .step (.read live) ?_
  simp only [Program.bind,ordinary]
  exact .step (.write live) .done

theorem static_block_defers_execution
    (made : Runs δ h (classElementClosure home body path) h₁ (.ok fn)) :
    Runs δ h (classStaticBlockDefinitionEvaluation home body path) h₁ (.ok ⟨fn⟩) := by
  exact Runs.bind_normal made .done

def syntheticSlots (ctx : ExecutionContext) (env : EnvId) (stack : ContextStack)
    (body : Node) (path : List Nat) : FunctionSlots :=
  {sourceText := [],params := emptyMethodParams,code := body,strict := true,thisMode := .strict,
   scope := env,privateEnv := ctx.privateEnv,origin := getActiveScriptOrModule stack,
   site := ⟨ctx.templateRoot,path⟩}

def syntheticCell (r : Realm) (slots : FunctionSlots) : Cell :=
  {base := Ordinary.create (some r.functionProto),realm := some r,callable := true,
   flavor := .function slots}

def withLength (f : Cell) : Cell :=
  {f with base := f.base.put lengthKey ⟨.data (.number (Number.ofInt 0)) false,false,true⟩}

/-- The synthetic object is allocated, given length zero and a home
object. No constructor, public function name, or body evaluation is needed. -/
theorem synthetic_allocation (top : h.contexts.head? = some ctx) (lexical : ctx.lexical = some env)
    (fresh : h.objects fn = none) :
    let slots := syntheticSlots ctx env h.contexts body path
    let start := syntheticCell ctx.realm slots
    let sized := withLength start
    Runs (objectDispatch r) h (classElementClosure home body path)
      (((h.set fn start).set fn sized).set fn {sized with homeObject := some home}) (.ok fn) := by
  intro slots start sized
  refine .step .contexts ?_
  simp only [Program.bind,top]
  refine .step .resolve ?_
  simp only [Program.bind,lexical]
  refine .step .resolve (.step .contexts ?_)
  simp only [Program.bind,top]
  refine .step .resolve (.step .contexts (.step (.alloc fresh) ?_))
  have found := h.get_set fn start
  have setLen := (h.set fn start).get_set fn sized
  refine .step (response := .ok true) (.invoke found (body := do write fn sized; return true)
    ?_ (.step (.write found) .done)) ?_
  · rfl
  exact .step (.read setLen) (.step (.write setLen) .done)

theorem static_env_after_body {instantiate : Program Unit} {stmt : Statement}
    (decls : Runs δ h instantiate h₁ (.ok ()))
    (bodyDone : Runs δ h₁ (completed r stmt) h₂ (.ok result))
    (top : h₂.contexts.head? = some ctx) (lexical : ctx.lexical = some env)
    (scope : h₂.envs env = some (.declarative record))
    (disposed : Runs δ h₂ (disposeResources r record.resources result) h₃ (.ok (.normal v))) :
    Runs δ h (evaluateClassStaticBlockBody r instantiate stmt) h₃ (.ok .undefined) := by
  apply Runs.bind_normal decls
  apply Runs.bind_normal bodyDone
  refine .step .contexts ?_
  simp only [Program.bind,top]
  refine .step .resolve ?_
  simp only [Program.bind,lexical]
  refine .step .resolve (.step (.readEnv scope) (.step .resolve ?_))
  simp only [Program.bind, pure, Program.done]
  exact Runs.bind_normal disposed .done

theorem static_disposal_failure {instantiate : Program Unit} {stmt : Statement}
    (decls : Runs δ h instantiate h₁ (.ok ()))
    (bodyDone : Runs δ h₁ (completed r stmt) h₂ (.ok result))
    (top : h₂.contexts.head? = some ctx) (lexical : ctx.lexical = some env)
    (scope : h₂.envs env = some (.function record))
    (disposed : Runs δ h₂ (disposeResources r record.resources result) h₃ (.ok (.throw thrown))) :
    Runs δ h (evaluateClassStaticBlockBody r instantiate stmt) h₃ (.error (.thrown thrown)) := by
  apply Runs.bind_normal decls
  apply Runs.bind_normal bodyDone
  refine .step .contexts ?_
  simp only [Program.bind,top]
  refine .step .resolve ?_
  simp only [Program.bind,lexical]
  refine .step .resolve (.step (.readEnv scope) (.step .resolve ?_))
  simp only [Program.bind, pure, Program.done]
  exact Runs.bind_normal disposed .done

theorem default_call :
    defaultClassConstructor r ctor none args = .raise .typeError := rfl

theorem default_base (found : h.objects ctor = some c) (base : c.constructorKind = .base)
    (allocated : Runs δ h (ordinaryCreateFromConstructor r nt Realm.objectProto) h₁ (.ok obj))
    (initialized : Runs δ h₁ (initializeInstanceElements r obj ctor) h₂ (.ok ())) :
    Runs δ h (defaultClassConstructor r ctor (some nt) args) h₂ (.ok obj) := by
  refine .step (.read found) ?_
  simp only [Program.bind,base]
  exact Runs.bind_normal allocated (Runs.bind_normal initialized .done)

theorem null_super (found : h.objects ctor = some c) (derived : c.constructorKind = .derived)
    (proto : Executes δ h (.invoke ctor .getProto) h (.ok none)) :
    Runs δ h (defaultClassConstructor r ctor (some nt) args) h (.error (.fault .typeError)) := by
  refine .step (.read found) ?_
  simp only [Program.bind,derived]
  exact .step proto .done

theorem nonconstructor_super (found : h.objects ctor = some c) (derived : c.constructorKind = .derived)
    (proto : Executes δ h (.invoke ctor .getProto) h (.ok (some parent)))
    (present : h.objects parent = some pc) (notCtor : pc.constructor = false) :
    Runs δ h (defaultClassConstructor r ctor (some nt) args) h (.error (.fault .typeError)) := by
  refine .step (.read found) ?_
  simp only [Program.bind,derived]
  refine .step proto (.step (.read present) ?_)
  simp only [Program.bind,notCtor]
  exact .done

theorem derived_forwards_args (found : h.objects ctor = some c) (derived : c.constructorKind = .derived)
    (proto : Executes δ h (.invoke ctor .getProto) h (.ok (some parent)))
    (present : h.objects parent = some pc) (valid : pc.constructor = true)
    (superCall : Executes δ h (.invoke parent (.construct args nt)) h₁ (.ok obj))
    (initialized : Runs δ h₁ (initializeInstanceElements r obj ctor) h₂ (.ok ())) :
    Runs δ h (defaultClassConstructor r ctor (some nt) args) h₂ (.ok obj) := by
  refine .step (.read found) ?_
  simp only [Program.bind,derived]
  refine .step proto (.step (.read present) ?_)
  simp only [Program.bind,valid]
  refine .step superCall ?_
  simp only [Program.bind]
  exact Runs.bind_normal initialized .done

theorem failed_super_skips_fields (found : h.objects ctor = some c) (derived : c.constructorKind = .derived)
    (proto : Executes δ h (.invoke ctor .getProto) h (.ok (some parent)))
    (present : h.objects parent = some pc) (valid : pc.constructor = true)
    (superCall : Executes δ h (.invoke parent (.construct args nt)) h₁ (.error err)) :
    Runs δ h (defaultClassConstructor r ctor (some nt) args) h₁ (.error err) := by
  refine .step (.read found) ?_
  simp only [Program.bind,derived]
  refine .step proto (.step (.read present) ?_)
  simp only [Program.bind,valid]
  exact .step superCall .done

theorem private_class_name (p : PrivateName) :
    createDefaultClassConstructor r (.inr p) parent =
      createDefaultClassConstructor r (.inl (.str p.description)) parent := rfl

theorem builtin_allocation (s : JSString) (fresh : h.objects ctor = none) :
    let blank := builtinCell r .defaultClassConstructor (some parent)
    let sized := withLength blank
    let named := {sized with initialName := some s}
    let final := {named with base := named.base.put (key "name") ⟨.data (.string s) false,false,true⟩}
    Runs (objectDispatch r) h (createDefaultClassConstructor r (.inl (.str s)) parent)
      ((((h.set ctor blank).set ctor sized).set ctor named).set ctor final) (.ok ctor) := by
  intro blank sized named final
  have allocated := h.get_set ctor blank
  have givenLength := (h.set ctor blank).get_set ctor sized
  have givenName := ((h.set ctor blank).set ctor sized).get_set ctor named
  refine .step (.alloc fresh) ?_
  refine .step (response := .ok true) (.invoke allocated (body := do write ctor sized; return true)
    ?_ (.step (.write allocated) .done)) ?_
  · rfl
  refine .step (.read givenLength) (.step (.write givenLength) ?_)
  refine .step (response := .ok true) (.invoke givenName (body := do write ctor final; return true)
    ?_ (.step (.write givenName) .done)) .done
  rfl

theorem base_allocates_before_initialization (found : h.objects ctor = some c)
    (base : c.constructorKind = .base)
    (proto : Executes δ h (.invoke nt (.get (key "prototype") (.object nt))) h₁
      (.ok (.object parent))) (fresh : h₁.objects obj = none)
    (initialized : Runs δ (h₁.set obj {base := Ordinary.create (some parent)})
      (initializeInstanceElements r obj ctor) h₂ (.ok ())) :
    Runs δ h (defaultClassConstructor r ctor (some nt) args) h₂ (.ok obj) := by
  apply default_base found base _ initialized
  exact .step proto (.step (.alloc fresh) .done)

theorem initializer_failure_propagates (found : h.objects ctor = some c)
    (base : c.constructorKind = .base)
    (allocated : Runs δ h (ordinaryCreateFromConstructor r nt Realm.objectProto) h₁ (.ok obj))
    (failed : Runs δ h₁ (initializeInstanceElements r obj ctor) h₂ (.error err)) :
    Runs δ h (defaultClassConstructor r ctor (some nt) args) h₂ (.error err) := by
  refine .step (.read found) ?_
  simp only [Program.bind,base]
  exact Runs.bind_normal allocated (Runs.bind_abrupt failed)

def syncResource (obj dispose : ObjectId) : DisposableResource :=
  ⟨some obj,false,some dispose,by simp⟩

theorem static_uses_receiver (v thrown : Value)
    (top : h.contexts.head? = some ctx) (lexical : ctx.lexical = some env)
    (scope : h.envs env = some (.function record))
    (resources : record.resources = [syncResource obj fn])
    (method : h.objects fn = some c) (callable : c.callable = true)
    (failed : Executes δ h (.invoke fn (.call (.object obj) [])) h₁ (.error (.thrown thrown))) :
    Runs δ h (evaluateClassStaticBlockBody r (.done ()) (.done (.normal (some v))))
      h₁ (.error (.thrown thrown)) := by
  apply static_disposal_failure .done (result := .normal (some v)) .done top lexical scope
  rw [resources]
  refine .step (.read method) ?_
  simp only [Program.bind,callable]
  exact .step failed .done

theorem static_suppressed_error {suppressed : ObjectId} (prior disposal : Value)
    (top : h.contexts.head? = some ctx) (lexical : ctx.lexical = some env)
    (scope : h.envs env = some (.function record))
    (resources : record.resources = [syncResource obj fn])
    (method : h.objects fn = some c) (callable : c.callable = true)
    (failed : Executes δ h (.invoke fn (.call (.object obj) [])) h₁ (.error (.thrown disposal)))
    (fresh : h₁.objects suppressed = none)
    (installed : Runs δ (h₁.set suppressed (errorCell (r.errorProto .suppressed)))
      (installSuppressed suppressed disposal prior) h₂ (.ok ())) :
    Runs δ h (evaluateClassStaticBlockBody r (.done ()) (.fail (.thrown prior)))
      h₂ (.error (.thrown (.object suppressed))) := by
  apply static_disposal_failure .done (result := .throw prior) .done top lexical scope
  rw [resources]
  refine .step (.read method) ?_
  simp only [Program.bind,callable]
  refine .step failed (.step (.alloc fresh) ?_)
  simp only [Program.bind,bind,Program.bind_assoc]
  apply Runs.bind_normal installed
  exact .done

end Checks.ClassElements
