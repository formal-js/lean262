module

public import Ecma262.Runtime.GeneratorFunctionsLayout
public import Ecma262.Runtime.ErrorFamilies.Dispatch
public import Ecma262.Runtime.PromiseAudit.States.Control
public import Ecma262.Runtime.CollectionInstances
public import Ecma262.Runtime.DynamicAudit

@[expose] public section

namespace Ecma262.Runtime.GeneratorFunctions
open ReferenceRecords PromiseAudit
open NativeErrors (asValue)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {mode : Bool} {r caller : Realm} {h f : Heap} {fn target : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

/-- The receiver is unused. The active function supplies the default new
target, before any conversion, host hook or compilation is attempted. -/
theorem direct (mode : Bool) (r : Realm) (fn : ObjectId) (recv : Value)
    (args : List Value) (opts : ScriptSyntax.Options) :
    let make := generatorFunctionConstructor r fn (some fn) mode args opts
    builtinConstruct r fn (.generatorFunctionCtor mode) args fn opts = some make ∧
    builtinCall r fn (.generatorFunctionCtor mode) recv args opts = asValue make := ⟨rfl,rfl⟩

structure Constructor (mode : Bool) (r : Realm) (h : Heap) (fn : ObjectId) : Prop where
  live : ∃ c, h.objects fn = some c ∧ c.flavor = .builtin (.generatorFunctionCtor mode) ∧
    c.realm = some r ∧ c.callable = true ∧ c.constructor = true

theorem Family.installed (layout : Family r h mode) : Constructor mode r h (r.generatorFunctionConstructor mode) := by
  obtain ⟨_,found,owner,flavor,callable,ctor,_⟩ := layout.function
  exact ⟨_,found,flavor,owner,callable,ctor⟩

theorem Constructor.construct_iff (code : Constructor mode r h fn) (args : List Value) (target : ObjectId)
    {out : Outcome ObjectId} :
    Runs (ecmaDispatch caller opts host policy) h (construct fn args (some target)) f out ↔
      Runs (ecmaDispatch caller opts host policy) h
        (active r fn (generatorFunctionConstructor r fn (some target) mode args opts)) f out := by
  obtain ⟨_,found,flavor,owner,_,enabled⟩ := code.live
  apply StringInstances.invoke_iff found
  simp only [ecmaDispatch,runtimeDispatch,flavor,builtinBody,owner,enabled,↓reduceIte]
  rfl

theorem Constructor.call_construct (code : Constructor mode r h fn) (recv : Value) (args : List Value)
    {out : Outcome Value} :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) f out ↔
    Runs (ecmaDispatch caller opts host policy) h (asValue (construct fn args)) f out := by
  have callable : Code r h fn (.generatorFunctionCtor mode) := by
    obtain ⟨_,found,flavor,owner,callable,_⟩ := code.live
    exact ⟨_,found,flavor,owner,callable⟩
  rw [callable.call_iff,(direct mode r fn recv args opts).2]
  change Runs _ _ (withContext (ErrorFamilies.context r fn) (exposeThrow _ _)) _ _ ↔ _
  rw [ErrorFamilies.wrap]
  unfold asValue
  rw [Conventions.question_iff,Conventions.question_iff]
  have same (u : Heap) (res : Outcome ObjectId) :
      Runs (ecmaDispatch caller opts host policy) h (construct fn args) u res ↔
      Runs (ecmaDispatch caller opts host policy) h
        (withContext (ErrorFamilies.context r fn)
          (exposeThrow r (generatorFunctionConstructor r fn (some fn) mode args opts))) u res :=
    code.construct_iff args fn
  simp only [same]

theorem Family.defaultPrototype (layout : Family r h mode) (frame : Realm) (callerFn : ObjectId) :
    Runs (ecmaDispatch caller opts host policy) (entered frame callerFn h)
      (getPrototypeFromConstructor r (r.generatorFunctionConstructor mode) (fun realm => realm.generatorFunctionProto mode))
      (entered frame callerFn h) (.ok (r.generatorFunctionProto mode)) := by
  obtain ⟨c,found,_,flavor,_⟩ := layout.function
  have own := layout.forward
  unfold StandardObjects.own at own
  rw [found] at own
  unfold getPrototypeFromConstructor
  exact Runs.bind_normal (CollectionInstances.builtin_get (code := .generatorFunctionCtor mode) (owner := frame) (fn := callerFn)
    (value := .object (r.generatorFunctionProto mode)) (w := false) (e := false) (b := false) found flavor own) .done

theorem Constructor.super_call {classRealm : Realm} {args : Arguments} {actual : List Value}
    {before start later : Heap} {env : EnvId} {frame : FunctionEnv} {o : ObjectId} {out : Outcome Value}
    (code : Constructor mode r start fn)
    (scope : EnvironmentRecords.CurrentThis before env (.function frame))
    (nt : frame.newTarget = some target)
    (superclass : method (ecmaDispatch caller opts host policy) frame.functionObject .getProto
      before h (.ok (some fn)))
    (arguments : Runs (ecmaDispatch caller opts host policy) h args start (.ok actual))
    (make : Runs (ecmaDispatch caller opts host policy) start
      (active r fn (generatorFunctionConstructor r fn (some target) mode actual opts)) later (.ok o))
    (init : initializeThis (ecmaDispatch caller opts host policy) classRealm o later f out) :
    Runs (ecmaDispatch caller opts host policy) before (superCall classRealm args) f out := by
  obtain ⟨c,found,_,_,_,enabled⟩ := code.live
  change run _ _ _ _ _
  rw [run_superCall]
  refine .inl ⟨before,.object target,⟨env,frame,scope,rfl,by simp [nt]⟩,?_⟩
  rw [fromTarget]
  refine .inl ⟨h,.object fn,⟨_,_,scope,.inl ⟨_,_,superclass,rfl,rfl⟩⟩,?_⟩
  refine .inl ⟨start,actual,arguments,.inl ⟨start,true,
    .inl ⟨start,c,⟨_,found,rfl,rfl⟩,rfl,by rw [enabled]⟩,?_⟩⟩
  have made := (code.construct_iff actual target).mpr make
  change run _ _ _ _ _ at made
  rw [Runtime.construct,run_invoke] at made
  exact .inl ⟨_,_,made,init⟩

theorem Family.method_call (layout : Family r h mode) (op : GeneratorMethod)
    (recv : Value) (args : List Value) :
    let δ := ecmaDispatch caller opts host policy
    ∃ fn, StandardObjects.own h (r.generatorProto mode) (.str (methodName op)) =
      some (StandardObjects.Attributes.data {} (.object fn)) ∧
      ∀ f out, Runs δ h (call (.object fn) recv args) f out ↔
        Runs δ h (active r fn (if mode then asyncGeneratorMethod r op recv (argument args 0)
          else generatorMethod r op recv (argument args 0))) f out := by
  obtain ⟨o,own,⟨_,live,owner,kind,yes,_⟩,_⟩ := layout.methods op
  have entry : Code r h o (.generatorMethod mode op) := ⟨_,live,kind,owner,yes⟩
  refine ⟨o,own,?_⟩
  intro after out
  rw [entry.call_iff]
  cases mode <;> rfl

end Ecma262.Runtime.GeneratorFunctions
