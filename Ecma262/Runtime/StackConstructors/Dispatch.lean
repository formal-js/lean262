module

public import Ecma262.Runtime.StackConstructors.Installation
public import Ecma262.Runtime.WeakConstructors.Dispatch
public import Ecma262.Runtime.Instances
public import Ecma262.Runtime.ArrayInstances.Execution

@[expose] public section

namespace Ecma262.Runtime.StackConstructors
open StandardObjects
open WeakConstructors (active enter wrap Entry)
open CollectionKeys.Methods

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {initial r : Realm} {h mid final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {mode : Bool} {δ : Dispatch}
  {op : DisposableMethod} {o : ObjectId} {args : List Value} {nt : Option ObjectId} {recv : Value}

theorem Record.call_iff (installed : Record r h mode) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object (r.disposableConstructor mode)) recv args) final out ↔
    Runs (ecmaDispatch initial opts host policy) h (wrap r (r.disposableConstructor mode) (.raise .typeError)) final out := by
  rw [installed.ctor.call_iff]
  rfl

theorem Record.reject_call (installed : Record r h mode) (fresh : h.objects o = none)
    (recv : Value) (args : List Value) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object (r.disposableConstructor mode)) recv args)
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object o))) := by
  apply installed.call_iff.mpr
  exact withContext_restores _ h ((enter h r (r.disposableConstructor mode)).set o
    (errorCell (r.errorProto (.native .typeError)))) _ _ _
    (Runs.expose_fault r (kind := .typeError) .done fresh)

theorem Record.construct_iff (installed : Record r h mode) :
    Runs (ecmaDispatch initial opts host policy) h (construct (r.disposableConstructor mode) args nt) final out ↔
    Runs (ecmaDispatch initial opts host policy) h (wrap r (r.disposableConstructor mode)
      (disposableConstructor r mode (some (nt.getD (r.disposableConstructor mode))))) final out := by
  obtain ⟨c,found,owner,tag,_,enabled,_⟩ := installed.ctor.live
  apply StringInstances.invoke_iff found
  simp only [ecmaDispatch,runtimeDispatch,tag,builtinBody,owner,enabled,ite_true,Option.bind_some]
  rfl

theorem Record.constructed (installed : Record r h mode)
    (run : Runs (ecmaDispatch initial opts host policy) (enter h r (r.disposableConstructor mode))
      (disposableConstructor r mode (some (nt.getD (r.disposableConstructor mode)))) final (.ok o)) :
    Runs (ecmaDispatch initial opts host policy) h (construct (r.disposableConstructor mode) args nt)
      {final with contexts := h.contexts} (.ok o) :=
  installed.construct_iff.mpr (withContext_restores _ _ _ _ _ _ (run.expose_normal r))


theorem Record.prototype (installed : Record r h mode) (stack : ContextStack) :
    let current := {h with contexts := stack}
    Runs (ecmaDispatch initial opts host policy) current (get (r.disposableConstructor mode) (key "prototype"))
      current (.ok (.object (r.disposableProto mode))) := by
  intro current
  obtain ⟨c,found,_,tag,_⟩ := installed.ctor.live
  have prop := installed.forward
  simp only [own,found,Option.bind_some] at prop
  have seen : current.objects (r.disposableConstructor mode) = some c := found
  refine .step (.invoke seen
    (body := ordinaryGet (r.disposableConstructor mode) (key "prototype") (.object (r.disposableConstructor mode))) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody]
  · refine .step (.invoke seen (body := .done (some (constant.data (.object (r.disposableProto mode)))))
      ?_ .done) .done
    simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody,prop]

theorem Record.direct (installed : Record r h mode) :
    let current := enter h r (r.disposableConstructor mode)
    Runs (ecmaDispatch initial opts host policy) current
      (getPrototypeFromConstructor r (r.disposableConstructor mode) (fun owner => owner.disposableProto mode))
      current (.ok (r.disposableProto mode)) :=
  Runs.bind_normal (installed.prototype (active r (r.disposableConstructor mode) :: h.contexts)) .done

theorem Record.heritage (installed : Record r h mode) (caller : Realm) :
    Runs (ecmaDispatch initial opts host policy) h
      (ClassDefinition.superclassParents caller (.object (r.disposableConstructor mode))) h
      (.ok ⟨some (r.disposableProto mode),r.disposableConstructor mode⟩) := by
  obtain ⟨_,found,_,_,_,enabled,_⟩ := installed.ctor.live
  refine .step (.read found) ?_
  simp only [enabled,ite_true,Program.bind,Bind.bind,pure,Program.done]
  exact Runs.bind_normal (installed.prototype h.contexts) .done


open ReferenceRecords in
theorem Record.super_call {caller : Realm} {arguments : Arguments} {start : Heap}
    {env : EnvId} {frame : FunctionEnv} {target : ObjectId}
    (installed : Record r start mode)
    (scope : EnvironmentRecords.CurrentThis h env (.function frame))
    (nt : frame.newTarget = some target)
    (superclass : method (ecmaDispatch initial opts host policy) frame.functionObject .getProto
      h mid (.ok (some (r.disposableConstructor mode))))
    (actual : Runs (ecmaDispatch initial opts host policy) mid arguments start (.ok args))
    (action : followed
      (run (ecmaDispatch initial opts host policy) (wrap r (r.disposableConstructor mode)
        (disposableConstructor r mode (some target))))
      (initializeThis (ecmaDispatch initial opts host policy) caller) start final out) :
    Runs (ecmaDispatch initial opts host policy) h (superCall caller arguments) final out := by
  obtain ⟨c,found,_,_,_,enabled,_⟩ := installed.ctor.live
  change run _ _ _ _ _
  rw [run_superCall]
  refine .inl ⟨h,.object target,⟨env,frame,scope,rfl,by simp [nt]⟩,?_⟩
  rw [fromTarget]
  refine .inl ⟨mid,.object (r.disposableConstructor mode),⟨_,_,scope,.inl ⟨_,_,superclass,rfl,rfl⟩⟩,?_⟩
  refine .inl ⟨start,args,actual,.inl ⟨start,true,
    .inl ⟨start,c,⟨_,found,rfl,rfl⟩,rfl,by rw [enabled]⟩,?_⟩⟩
  rcases action with ⟨later,o,made,init⟩|⟨err,raised,eq⟩
  · exact .inl ⟨later,o,Conventions.method_iff.mp
      ((installed.construct_iff (nt := some target)).mpr made),init⟩
  · exact .inr ⟨err,Conventions.method_iff.mp
      ((installed.construct_iff (nt := some target)).mpr raised),eq⟩

/-- The async builtin uses the full promise-creating call protocol.
Its brand check takes place inside AsyncFunctionStart. -/
def action (r : Realm) (mode : Bool) (op : DisposableMethod) (recv : Value) (args : List Value) :=
  if mode && decide (op = .dispose) then disposeAsyncCall r (asyncDisposal r) recv
    else disposableMethod r mode op recv args

theorem method_call (entry : Entry r h o (.disposable mode op) (title mode op) op.arity false) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object o) recv args) final out ↔
      Runs (ecmaDispatch initial opts host policy) h (wrap r o (action r mode op recv args)) final out := by
  rw [entry.call_iff]
  cases mode <;> cases op <;> rfl

def names (mode : Bool) :=
  [if mode then "AsyncDisposableState" else "DisposableState","DisposableResourceStack"]

def skeleton (p : ObjectId) (mode : Bool) := ordinaryWithSlots (some p) (names mode)

def cell (p : ObjectId) (mode : Bool) := ((skeleton p mode).initializeSlots (names mode)).withStack mode {}

def create (h : Heap) (o p : ObjectId) (mode : Bool) :=
  (h.set o (skeleton p mode)).set o (cell p mode)

theorem shape (p : ObjectId) (mode : Bool) :
    Instances.FreshOrdinary (cell p mode) p ∧ (cell p mode).typedArray = none ∧
    (cell p mode).undefinedSlots = [] ∧ (cell p mode).stackSlots mode = some {} ∧
    (cell p mode).stackSlots (!mode) = none := by
  cases mode <;> exact ⟨⟨rfl,rfl,rfl,fun _ => rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem constructor_iff :
    Runs δ h (disposableConstructor r mode (some ctor)) final out ↔
      (∃ before p o, Runs δ h (getPrototypeFromConstructor r ctor (fun realm =>
          realm.disposableProto mode)) before (.ok p) ∧ before.objects o = none ∧
        final = create before o p mode ∧ out = .ok o) ∨
      (∃ err, Runs δ h (getPrototypeFromConstructor r ctor (fun realm =>
          realm.disposableProto mode)) final (.error err) ∧ out = .error err) := by
  simp only [disposableConstructor,ordinaryCreateFromConstructor,Bind.bind,Program.bind_assoc]
  rw [Conventions.question_iff]
  apply or_congr_left
  constructor
  · rintro ⟨before,p,look,post⟩
    obtain ⟨allocated,obj,alloc,rest⟩ := Conventions.steps_iff.mp post
    obtain ⟨id,free,rfl,rfl⟩ := ArrayInstances.alloc_iff.mp alloc
    have live : (before.set id (skeleton p mode)).objects id = some (skeleton p mode) := Heap.get_set ..
    dsimp only [Conventions.continueWith] at rest
    erw [read_at live,write_at live] at rest
    cases rest
    exact ⟨before,p,id,look,free,rfl,rfl⟩
  · rintro ⟨before,p,id,look,free,rfl,rfl⟩
    have live : (before.set id (skeleton p mode)).objects id = some (skeleton p mode) := Heap.get_set ..
    exact ⟨before,p,look,.step (.alloc free) (.step (.read live) (.step (.write live) .done))⟩

theorem Record.new (installed : Record r h mode) (fresh : h.objects o = none) (args : List Value) :
    Runs (ecmaDispatch initial opts host policy) h (construct (r.disposableConstructor mode) args)
      (create h o (r.disposableProto mode) mode) (.ok o) := by
  let start := enter h r (r.disposableConstructor mode)
  apply installed.constructed (nt := none) (args := args)
    (final := create start o (r.disposableProto mode) mode)
  exact constructor_iff.mpr (.inl ⟨start,_,o,installed.direct,fresh,rfl,rfl⟩)

end Ecma262.Runtime.StackConstructors
