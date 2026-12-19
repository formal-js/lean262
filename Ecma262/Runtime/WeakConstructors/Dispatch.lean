module

public import Ecma262.Runtime.WeakConstructors.Installation
public import Ecma262.Runtime.StringInstances
public import Ecma262.Runtime.ReferenceRecords.Super
public import Ecma262.Runtime.FunctionExecution
public import Ecma262.CollectionKeys.Methods

@[expose] public section

namespace Ecma262.Runtime.WeakConstructors
open StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {initial r : Realm} {h mid final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {k : Family} {ctor includeRef : Bool}
  {name : JSString} {arity : Nat} {op : WeakMethod} {o : ObjectId}
  {args : List Value} {nt : Option ObjectId} {recv : Value}

def active (r : Realm) (o : ObjectId) : ExecutionContext := {realm := r,function := some o}
def enter (h : Heap) (r : Realm) (o : ObjectId) : Heap :=
  {h with contexts := active r o :: h.contexts}
def wrap (r : Realm) (o : ObjectId) (p : Program α) :=
  withContext (active r o) (exposeThrow r p)

theorem Entry.call_iff {code : Builtin} (entry : Entry r h o code name arity ctor) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object o) recv args) final out ↔
    Runs (ecmaDispatch initial opts host policy) h
      (wrap r o (builtinCall r o code recv args opts)) final out := by
  obtain ⟨c,found,owner,tag,callable,_⟩ := entry.live
  have selected : (ecmaDispatch initial opts host policy).body h.contexts o c (.call recv args) =
      some (wrap r o (builtinCall r o code recv args opts)) := by
    simp only [ecmaDispatch,runtimeDispatch,tag,builtinBody,owner,Option.map_some,wrap,active]
  rw [← StringInstances.invoke_iff found selected]
  change Runs _ _ (Program.bind (read o) (fun c =>
    if c.callable then invoke o (.call recv args) else .raise .typeError)) _ _ ↔ _
  rw [CollectionKeys.Methods.read_at found,callable,ite_eq_left rfl]

theorem Record.call_iff (installed : Record r h k includeRef) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object (k.ctor r)) recv args) final out ↔
    Runs (ecmaDispatch initial opts host policy) h (wrap r (k.ctor r) (.raise .typeError)) final out := by
  rw [installed.ctor.call_iff]
  cases k <;> rfl

theorem Record.reject_call (installed : Record r h k includeRef) (fresh : h.objects o = none)
    (recv : Value) (args : List Value) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object (k.ctor r)) recv args)
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object o))) := by
  apply installed.call_iff.mpr
  exact withContext_restores _ h ((enter h r (k.ctor r)).set o
    (errorCell (r.errorProto (.native .typeError)))) _ _ _
    (Runs.expose_fault r (kind := .typeError) .done fresh)

theorem Record.construct_iff (installed : Record r h k includeRef) :
    Runs (ecmaDispatch initial opts host policy) h (construct (k.ctor r) args nt) final out ↔
    Runs (ecmaDispatch initial opts host policy) h (wrap r (k.ctor r)
      (weakConstructor r k.kind (some (nt.getD (k.ctor r))) args)) final out := by
  obtain ⟨c,found,owner,tag,_,enabled,_⟩ := installed.ctor.live
  apply StringInstances.invoke_iff found
  simp only [ecmaDispatch,runtimeDispatch,tag,builtinBody,owner,enabled,ite_true,Option.bind_some]
  rfl

theorem Record.constructed (installed : Record r h k includeRef)
    (run : Runs (ecmaDispatch initial opts host policy) (enter h r (k.ctor r))
      (weakConstructor r k.kind (some (nt.getD (k.ctor r))) args) final (.ok o)) :
    Runs (ecmaDispatch initial opts host policy) h (construct (k.ctor r) args nt)
      {final with contexts := h.contexts} (.ok o) :=
  installed.construct_iff.mpr (withContext_restores _ _ _ _ _ _ (run.expose_normal r))

theorem Record.reject_new (installed : Record r h k includeRef) (fresh : h.objects o = none)
    (run : Runs (ecmaDispatch initial opts host policy) (enter h r (k.ctor r))
      (weakConstructor r k.kind (some (nt.getD (k.ctor r))) args)
      (enter h r (k.ctor r)) (.error (.fault .typeError))) :
    Runs (ecmaDispatch initial opts host policy) h (construct (k.ctor r) args nt)
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object o))) :=
  installed.construct_iff.mpr (withContext_restores _ _ _ _ _ _ (run.expose_fault r fresh))

theorem Record.prototype (installed : Record r h k includeRef) (stack : ContextStack) :
    let current := {h with contexts := stack}
    Runs (ecmaDispatch initial opts host policy) current (get (k.ctor r) (key "prototype"))
      current (.ok (.object (k.proto r))) := by
  intro current
  obtain ⟨c,found,_,tag,_⟩ := installed.ctor.live
  have prop := installed.forward
  simp only [own,found,Option.bind_some] at prop
  have seen : current.objects (k.ctor r) = some c := found
  refine .step (.invoke seen
    (body := ordinaryGet (k.ctor r) (key "prototype") (.object (k.ctor r))) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody]
  · refine .step (.invoke seen (body := .done (some (constant.data (.object (k.proto r)))))
      ?_ .done) .done
    simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody,prop]

theorem Record.direct (installed : Record r h k includeRef) :
    let current := enter h r (k.ctor r)
    Runs (ecmaDispatch initial opts host policy) current
      (getPrototypeFromConstructor r (k.ctor r) (fun owner => k.proto owner))
      current (.ok (k.proto r)) :=
  Runs.bind_normal (installed.prototype (active r (k.ctor r) :: h.contexts)) .done

theorem Record.heritage (installed : Record r h k includeRef) (caller : Realm) :
    Runs (ecmaDispatch initial opts host policy) h
      (ClassDefinition.superclassParents caller (.object (k.ctor r))) h
      (.ok ⟨some (k.proto r),k.ctor r⟩) := by
  obtain ⟨_,found,_,_,_,enabled,_⟩ := installed.ctor.live
  refine .step (.read found) ?_
  simp only [enabled,ite_true,Program.bind,Bind.bind,pure,Program.done]
  exact Runs.bind_normal (installed.prototype h.contexts) .done

theorem method_call (entry : Entry r h o (.weak op) name arity false) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object o) recv args) final out ↔
      Runs (ecmaDispatch initial opts host policy) h (wrap r o (weakMethod r op recv args)) final out :=
  entry.call_iff

/-- The method remains installed when a fresh instance is allocated.
The heap condition mentions only its own function cell. -/
theorem Entry.after {code : Builtin} (entry : Entry r h o code name arity ctor)
    (same : final.objects o = h.objects o) : Entry r final o code name arity ctor := by
  obtain ⟨c,found,props⟩ := entry.live
  exact ⟨c,same.trans found,props⟩

theorem Entry.fresh_ne {code : Builtin} (entry : Entry r h o code name arity ctor)
    (fresh : h.objects obj = none) : o ≠ obj := by
  obtain ⟨_,found,_⟩ := entry.live
  rintro rfl
  rw [fresh] at found
  contradiction

open ReferenceRecords in
theorem Record.super_call {caller : Realm} {arguments : Arguments} {start : Heap}
    {env : EnvId} {frame : FunctionEnv} {target : ObjectId}
    (installed : Record r start k includeRef)
    (scope : EnvironmentRecords.CurrentThis h env (.function frame))
    (nt : frame.newTarget = some target)
    (superclass : method (ecmaDispatch initial opts host policy) frame.functionObject .getProto
      h mid (.ok (some (k.ctor r))))
    (actual : Runs (ecmaDispatch initial opts host policy) mid arguments start (.ok args))
    (action : followed
      (run (ecmaDispatch initial opts host policy) (wrap r (k.ctor r)
        (weakConstructor r k.kind (some target) args)))
      (initializeThis (ecmaDispatch initial opts host policy) caller) start final out) :
    Runs (ecmaDispatch initial opts host policy) h (superCall caller arguments) final out := by
  obtain ⟨c,found,_,_,_,enabled,_⟩ := installed.ctor.live
  change run _ _ _ _ _
  rw [run_superCall]
  refine .inl ⟨h,.object target,⟨env,frame,scope,rfl,by simp [nt]⟩,?_⟩
  rw [fromTarget]
  refine .inl ⟨mid,.object (k.ctor r),⟨_,_,scope,.inl ⟨_,_,superclass,rfl,rfl⟩⟩,?_⟩
  refine .inl ⟨start,args,actual,.inl ⟨start,true,
    .inl ⟨start,c,⟨_,found,rfl,rfl⟩,rfl,by rw [enabled]⟩,?_⟩⟩
  rcases action with ⟨later,o,made,init⟩|⟨err,raised,eq⟩
  · exact .inl ⟨later,o,Conventions.method_iff.mp
      ((installed.construct_iff (nt := some target)).mpr made),init⟩
  · exact .inr ⟨err,Conventions.method_iff.mp
      ((installed.construct_iff (nt := some target)).mpr raised),eq⟩

end Ecma262.Runtime.WeakConstructors
