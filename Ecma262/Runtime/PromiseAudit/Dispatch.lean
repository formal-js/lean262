module

public import Ecma262.Runtime.PromiseAudit.Properties
public import Ecma262.Runtime.ReferenceRecords.Super

@[expose] public section

namespace Ecma262.Runtime.PromiseAudit
open ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r caller : Realm} {h f : Heap} {fn target : ObjectId} {op : Builtin}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {i : Nat}

/-- Writable own properties may change without changing the installed code. -/
structure Code (r : Realm) (h : Heap) (fn : ObjectId) (op : Builtin) : Prop where
  live : ∃ c, h.objects fn = some c ∧ c.flavor = .builtin op ∧ c.realm = some r ∧ c.callable = true

structure Constructor (r : Realm) (h : Heap) (fn : ObjectId) : Prop where
  live : ∃ c, h.objects fn = some c ∧ c.flavor = .builtin .promiseCtor ∧ c.realm = some r ∧
    c.callable = true ∧ c.constructor = true

theorem Properties.constructorAt (props : Properties r h i) : Constructor r h r.promiseConstructor := by
  obtain ⟨_,found,flavor,_,owner,canCall,canMake,_⟩ := props.function
  exact ⟨_,found,flavor,owner,canCall,canMake⟩

theorem Constructor.code (c : Constructor r h fn) : Code r h fn .promiseCtor := by
  obtain ⟨_,found,flavor,owner,canCall,_⟩ := c.live
  exact ⟨_,found,flavor,owner,canCall⟩

theorem Properties.speciesAt (props : Properties r h i) : Code r h ⟨i+8⟩ .species := by
  obtain ⟨_,found,flavor,owner,canCall,_⟩ := props.access
  exact ⟨_,found,flavor,owner,canCall⟩

theorem Installed.code (live : Installed r h i) {j name n}
    (mem : (j,name,n,op) ∈ functions i) : Code r h ⟨j⟩ op :=
  ⟨_,live.methods _ _ _ _ mem,rfl,rfl,rfl⟩

def context (r : Realm) (fn : ObjectId) : ExecutionContext :=
  {realm := r,function := some fn}

def entered (r : Realm) (fn : ObjectId) (h : Heap) :=
  {h with contexts := context r fn :: h.contexts}

def active (r : Realm) (fn : ObjectId) (p : Program α) : Program α :=
  withContext (context r fn) (exposeThrow r p)

theorem Code.call_iff (code : Code r h fn op) (recv : Value) (args : List Value)
    {out : Outcome Value} :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) f out ↔
      Runs (ecmaDispatch caller opts host policy) h
        (active r fn (builtinCall r fn op recv args opts)) f out := by
  obtain ⟨c,found,flavor,owner,callable⟩ := code.live
  have body : (ecmaDispatch caller opts host policy).body h.contexts fn c (.call recv args) =
      some (active r fn (builtinCall r fn op recv args opts)) := by
    simp only [ecmaDispatch,runtimeDispatch,flavor,builtinBody,owner,Option.map_some]
    rfl
  rw [←StringInstances.invoke_iff found body]
  change Runs _ _ (Program.bind (read fn) (fun c =>
    if c.callable then invoke fn (.call recv args) else .raise .typeError)) _ _ ↔ _
  constructor
  · intro proof
    cases proof with
    | step cmd tail =>
      obtain ⟨_,live,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      cases found.symm.trans live
      simpa only [Program.bind,callable,ite_true] using tail
  · intro proof
    refine .step (.read found) ?_
    simpa only [Program.bind,callable,ite_true] using proof

theorem Constructor.construct_iff (code : Constructor r h fn) (args : List Value) (target : ObjectId)
    {out : Outcome ObjectId} :
    Runs (ecmaDispatch caller opts host policy) h (construct fn args (some target)) f out ↔
      Runs (ecmaDispatch caller opts host policy) h
        (active r fn (promiseConstructor r (some target) (argument args 0))) f out := by
  obtain ⟨_,found,flavor,owner,_,enabled⟩ := code.live
  apply StringInstances.invoke_iff found
  simp only [ecmaDispatch,runtimeDispatch,flavor,builtinBody,owner,enabled,↓reduceIte]
  rfl

theorem direct (r : Realm) (fn target : ObjectId) (recv : Value)
    (args : List Value) (opts : ScriptSyntax.Options) :
    builtinConstruct r fn .promiseCtor args target opts =
      some (promiseConstructor r (some target) (argument args 0)) ∧
    builtinCall r fn .promiseCtor recv args opts = .raise .typeError := ⟨rfl,rfl⟩

/-- The executor is not inspected on a direct call, including when both
it and the receiver are objects with observable internal methods. -/
theorem Constructor.direct_call (code : Constructor r h fn) (recv : Value) (args : List Value)
    {err : ObjectId} (fresh : h.objects err = none) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  apply (code.code.call_iff recv args).mpr
  rw [(direct r fn fn recv args opts).2]
  have bad : Runs (ecmaDispatch caller opts host policy) (entered r fn h)
      (.raise .typeError : Program Value) (entered r fn h) (.error (.fault .typeError)) := .done
  exact withContext_restores _ h _ _ _ _ (bad.expose_fault r fresh)

theorem Constructor.construct (code : Constructor r h fn) {args : List Value} {o : ObjectId}
    (inner : Runs (ecmaDispatch caller opts host policy) (entered r fn h)
      (promiseConstructor r (some target) (argument args 0)) f (.ok o)) :
    Runs (ecmaDispatch caller opts host policy) h (Runtime.construct fn args (some target))
      {f with contexts := h.contexts} (.ok o) :=
  (code.construct_iff args target).mpr (withContext_restores _ h f _ _ _ (inner.expose_normal r))

/-- A derived constructor passes its own NewTarget through super. Its
instance initializers see the object returned after the executor has run. -/
theorem Constructor.super_call {classRealm : Realm} {args : Arguments} {actual : List Value}
    {before start later : Heap} {env : EnvId} {frame : FunctionEnv} {o : ObjectId} {out : Outcome Value}
    (code : Constructor r start fn)
    (scope : EnvironmentRecords.CurrentThis before env (.function frame))
    (nt : frame.newTarget = some target)
    (superclass : method (ecmaDispatch caller opts host policy) frame.functionObject .getProto
      before h (.ok (some fn)))
    (arguments : Runs (ecmaDispatch caller opts host policy) h args start (.ok actual))
    (make : Runs (ecmaDispatch caller opts host policy) start
      (active r fn (promiseConstructor r (some target) (argument actual 0))) later (.ok o))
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

theorem closures (r : Realm) (fn : ObjectId) (record : RecordId) (reject : Bool)
    (recv : Value) (args : List Value) (opts : ScriptSyntax.Options) :
    builtinCall r fn (.promiseClosure (.resolve record reject)) recv args opts =
      promiseResolvingFunction r record reject (argument args 0) ∧
    builtinCall r fn (.promiseClosure (.executor record)) recv args opts =
      promiseCapabilityExecutor record (argument args 0) (argument args 1) := ⟨rfl,rfl⟩

theorem Code.species (code : Code r h fn .species) (recv : Value) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) h (.ok recv) := by
  apply (code.call_iff recv args).mpr
  have body : Runs (ecmaDispatch caller opts host policy) (entered r fn h)
      (builtinCall r fn .species recv args opts) (entered r fn h) (.ok recv) := .done
  exact withContext_restores _ h (entered r fn h) _ _ _ (body.expose_normal r)

end Ecma262.Runtime.PromiseAudit
