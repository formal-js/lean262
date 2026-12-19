module

public import Ecma262.Runtime.ErrorFamilies.Installation
public import Ecma262.Runtime.ReferenceRecords.Super

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ErrorFamilies
open NativeErrors (asValue)
open ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {r caller : Realm} {h f : Heap} {k : ErrorKind} {fn target : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

/-- Direct calls ignore the receiver, and use the active function as
NewTarget. This is program equality before inserting any realm context. -/
theorem direct (r : Realm) (fn : ObjectId) (k : ErrorKind) (recv : Value)
    (args : List Value) (opts : ScriptSyntax.Options) :
    let make := errorConstructor r fn (some fn) k args
    builtinConstruct r fn (.errorCtor k) args fn opts = some make ∧
    builtinCall r fn (.errorCtor k) recv args opts = asValue make := ⟨rfl,rfl⟩

theorem subclass (r : Realm) (fn target : ObjectId) (k : ErrorKind)
    (args : List Value) (opts : ScriptSyntax.Options) :
    builtinConstruct r fn (.errorCtor k) args target opts =
      some (errorConstructor r fn (some target) k args) := rfl

/-- Only the fields used by dispatch are required. Changing a writable
property of a constructor cannot change these facts. -/
structure Code (r : Realm) (h : Heap) (fn : ObjectId) (k : ErrorKind) : Prop where
  installed : ∃ c, h.objects fn = some c ∧ c.flavor = .builtin (.errorCtor k) ∧
    c.realm = some r ∧ c.callable = true ∧ c.constructor = true

theorem Properties.code (props : Properties r h k) : Code r h (r.errorConstructor k) k := by
  obtain ⟨_,found,flavor,_,owner,canCall,canMake,_⟩ := props.function
  exact ⟨_,found,flavor,owner,canCall,canMake⟩

def context (r : Realm) (fn : ObjectId) : ExecutionContext :=
  {realm := r,function := some fn}

def entered (r : Realm) (fn : ObjectId) (h : Heap) :=
  {h with contexts := context r fn :: h.contexts}

def active (r : Realm) (fn : ObjectId) (k : ErrorKind) (args : List Value) (target : ObjectId) :=
  withContext (context r fn) (exposeThrow r (errorConstructor r fn (some target) k args))

private theorem capture_map (p : Program α) (φ : α → β) :
    (Program.bind p (fun a => Program.done (φ a))).capture =
      Program.bind p.capture (fun result => .done (result.map φ)) := by
  induction p with
  | endWith out => cases out <;> rfl
  | _ => simp only [Program.bind,Program.capture, *]

/-- Mapping a normal return across both runtime wrappers preserves
the fault exposure realm and restores the same caller stack. -/
theorem wrap (r : Realm) (fn : ObjectId) (p : Program ObjectId) :
    withContext (context r fn) (exposeThrow r (asValue p)) =
      asValue (withContext (context r fn) (exposeThrow r p)) := by
  have inject : exposeThrow r (asValue p) = asValue (exposeThrow r p) := by
    unfold exposeThrow
    rw [asValue,capture_map]
    simp only [asValue,Bind.bind,Program.bind_assoc]
    congr 1
    funext result
    cases result <;> simp only [Except.map,Program.bind_assoc] <;> rfl
  rw [inject]
  unfold withContext
  rw [asValue,capture_map]
  simp only [asValue,Bind.bind,Program.bind_assoc]
  repeat' (apply congrArg (Program.bind _); funext x)
  cases x <;> rfl

theorem Code.construct_iff (code : Code r h fn k) (args : List Value) (target : ObjectId)
    {out : Outcome ObjectId} :
    Runs (ecmaDispatch caller opts host policy) h (construct fn args (some target)) f out ↔
      Runs (ecmaDispatch caller opts host policy) h (active r fn k args target) f out := by
  obtain ⟨_,found,flavor,owner,_,enabled⟩ := code.installed
  apply StringInstances.invoke_iff found
  simp only [ecmaDispatch,runtimeDispatch,flavor,builtinBody,owner,enabled,↓reduceIte]
  rfl

theorem Code.call_iff (code : Code r h fn k) (recv : Value) (args : List Value)
    {out : Outcome Value} :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) f out ↔
      Runs (ecmaDispatch caller opts host policy) h (asValue (active r fn k args fn)) f out := by
  obtain ⟨c,found,flavor,owner,callable,_⟩ := code.installed
  have body : (ecmaDispatch caller opts host policy).body h.contexts fn c (.call recv args) =
      some (asValue (active r fn k args fn)) := by
    simp only [ecmaDispatch,runtimeDispatch,flavor,builtinBody,owner,Option.map_some]
    exact congrArg some (wrap _ _ _)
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

/-- Direct [[Call]] and [[Construct]] agree for all arguments, including
abrupt message coercion, an iterator that throws, and intervening heap
effects. The result type is the only difference at their interface. -/
theorem Code.call_construct (code : Code r h fn k) (recv : Value) (args : List Value)
    {out : Outcome Value} :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) f out ↔
    Runs (ecmaDispatch caller opts host policy) h (asValue (construct fn args)) f out := by
  rw [code.call_iff]
  unfold asValue
  rw [Conventions.question_iff,Conventions.question_iff]
  have same (u : Heap) (res : Outcome ObjectId) :
      Runs (ecmaDispatch caller opts host policy) h (construct fn args) u res ↔
      Runs (ecmaDispatch caller opts host policy) h (active r fn k args fn) u res :=
    code.construct_iff args fn
  simp only [same]

theorem Code.construct (code : Code r h fn k) {args : List Value} {o : ObjectId}
    (inner : Runs (ecmaDispatch caller opts host policy) (entered r fn h)
      (errorConstructor r fn (some target) k args) f (.ok o)) :
    Runs (ecmaDispatch caller opts host policy) h (Runtime.construct fn args (some target))
      {f with contexts := h.contexts} (.ok o) :=
  (code.construct_iff args target).mpr (withContext_restores _ h f _ _ _ (inner.expose_normal r))

/-- A derived class's super call forwards the derived NewTarget through
argument evaluation, performs the actual intrinsic construction and only
then initializes the subclass's this binding and instance elements. -/
theorem Code.super_call {classRealm : Realm} {args : Arguments} {actual : List Value} {before start later : Heap}
    {env : EnvId} {frame : FunctionEnv} {o : ObjectId} {out : Outcome Value}
    (code : Code r start fn k)
    (scope : EnvironmentRecords.CurrentThis before env (.function frame))
    (nt : frame.newTarget = some target)
    (superclass : method (ecmaDispatch caller opts host policy) frame.functionObject .getProto
      before h (.ok (some fn)))
    (arguments : Runs (ecmaDispatch caller opts host policy) h args start (.ok actual))
    (make : Runs (ecmaDispatch caller opts host policy) start (active r fn k actual target)
      later (.ok o))
    (init : initializeThis (ecmaDispatch caller opts host policy) classRealm o later f out) :
    Runs (ecmaDispatch caller opts host policy) before (superCall classRealm args) f out := by
  obtain ⟨c,found,_,_,_,enabled⟩ := code.installed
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

end Ecma262.Runtime.ErrorFamilies
