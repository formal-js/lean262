module

public import Ecma262.Runtime.BufferConstructors.Installation
public import Ecma262.Runtime.WeakConstructors.Dispatch

@[expose] public section

namespace Ecma262.Runtime.BufferConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

open StandardObjects
open WeakConstructors (Entry wrap active enter)

variable {initial r : Realm} {h mid final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {shared : Bool} {access : SharedAccess}
  {o : ObjectId} {args : List Value} {nt : Option ObjectId} {recv : Value}

theorem Record.call_iff (installed : Record r h shared access) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object (ctor shared r)) recv args) final out ↔
    Runs (ecmaDispatch initial opts host policy) h (wrap r (ctor shared r) (.raise .typeError)) final out := by
  rw [installed.constructor.call_iff]
  rfl

theorem Record.reject_call (installed : Record r h shared access) (fresh : h.objects o = none)
    (recv : Value) (args : List Value) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object (ctor shared r)) recv args)
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object o))) := by
  apply installed.call_iff.mpr
  exact withContext_restores _ h ((enter h r (ctor shared r)).set o
    (errorCell (r.errorProto (.native .typeError)))) _ _ _
    (Runs.expose_fault r (kind := .typeError) .done fresh)

theorem Record.construct_iff (installed : Record r h shared access) :
    Runs (ecmaDispatch initial opts host policy) h (construct (ctor shared r) args nt) final out ↔
    Runs (ecmaDispatch initial opts host policy) h (wrap r (ctor shared r)
      (arrayBufferConstructor r shared (some (nt.getD (ctor shared r))) args)) final out := by
  obtain ⟨c,found,owner,tag,_,enabled,_⟩ := installed.constructor.live
  apply StringInstances.invoke_iff found
  simp only [ecmaDispatch,runtimeDispatch,tag,builtinBody,owner,enabled,ite_true,Option.bind_some]
  rfl

theorem Record.constructed (installed : Record r h shared access)
    (run : Runs (ecmaDispatch initial opts host policy) (enter h r (ctor shared r))
      (arrayBufferConstructor r shared (some (nt.getD (ctor shared r))) args) final (.ok o)) :
    Runs (ecmaDispatch initial opts host policy) h (construct (ctor shared r) args nt)
      {final with contexts := h.contexts} (.ok o) :=
  installed.construct_iff.mpr (withContext_restores _ _ _ _ _ _ (run.expose_normal r))

theorem Record.prototype (installed : Record r h shared access) (stack : ContextStack) :
    let current := {h with contexts := stack}
    Runs (ecmaDispatch initial opts host policy) current (get (ctor shared r) (key "prototype"))
      current (.ok (.object (proto shared r))) := by
  intro current
  obtain ⟨c,found,_,tag,_⟩ := installed.constructor.live
  have prop := installed.forward
  simp only [own,found,Option.bind_some] at prop
  have seen : current.objects (ctor shared r) = some c := found
  refine .step (.invoke seen
    (body := ordinaryGet (ctor shared r) (key "prototype") (.object (ctor shared r))) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody]
  · refine .step (.invoke seen (body := .done (some (constant.data (.object (proto shared r)))))
      ?_ .done) .done
    simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody,prop]

theorem Record.direct (installed : Record r h shared access) :
    let current := enter h r (ctor shared r)
    Runs (ecmaDispatch initial opts host policy) current
      (getPrototypeFromConstructor r (ctor shared r) (fun owner => proto shared owner))
      current (.ok (proto shared r)) :=
  Runs.bind_normal (installed.prototype (active r (ctor shared r) :: h.contexts)) .done

theorem Record.heritage (installed : Record r h shared access) (caller : Realm) :
    Runs (ecmaDispatch initial opts host policy) h
      (ClassDefinition.superclassParents caller (.object (ctor shared r))) h
      (.ok ⟨some (proto shared r),ctor shared r⟩) := by
  obtain ⟨_,found,_,_,_,enabled,_⟩ := installed.constructor.live
  refine .step (.read found) ?_
  simp only [enabled,ite_true,Program.bind,Bind.bind,pure,Program.done]
  exact Runs.bind_normal (installed.prototype h.contexts) .done

open ReferenceRecords in
theorem Record.super_call {caller : Realm} {arguments : Arguments} {start : Heap}
    {env : EnvId} {frame : FunctionEnv} {target : ObjectId}
    (installed : Record r start shared access)
    (scope : EnvironmentRecords.CurrentThis h env (.function frame))
    (nt : frame.newTarget = some target)
    (superclass : method (ecmaDispatch initial opts host policy) frame.functionObject .getProto
      h mid (.ok (some (ctor shared r))))
    (actual : Runs (ecmaDispatch initial opts host policy) mid arguments start (.ok args))
    (action : followed
      (run (ecmaDispatch initial opts host policy) (wrap r (ctor shared r)
        (arrayBufferConstructor r shared (some target) args)))
      (initializeThis (ecmaDispatch initial opts host policy) caller) start final out) :
    Runs (ecmaDispatch initial opts host policy) h (superCall caller arguments) final out := by
  obtain ⟨c,found,_,_,_,enabled,_⟩ := installed.constructor.live
  change run _ _ _ _ _
  rw [run_superCall]
  refine .inl ⟨h,.object target,⟨env,frame,scope,rfl,by simp [nt]⟩,?_⟩
  rw [fromTarget]
  refine .inl ⟨mid,.object (ctor shared r),⟨_,_,scope,.inl ⟨_,_,superclass,rfl,rfl⟩⟩,?_⟩
  refine .inl ⟨start,args,actual,.inl ⟨start,true,
    .inl ⟨start,c,⟨_,found,rfl,rfl⟩,rfl,by rw [enabled]⟩,?_⟩⟩
  rcases action with ⟨later,o,made,init⟩|⟨err,raised,eq⟩
  · exact .inl ⟨later,o,Conventions.method_iff.mp
      ((installed.construct_iff (nt := some target)).mpr made),init⟩
  · exact .inr ⟨err,Conventions.method_iff.mp
      ((installed.construct_iff (nt := some target)).mpr raised),eq⟩


theorem Record.fault (installed : Record r h shared access) (fresh : final.objects o = none)
    (run : Runs (ecmaDispatch initial opts host policy) (enter h r (ctor shared r))
      (arrayBufferConstructor r shared (some (nt.getD (ctor shared r))) args)
      final (.error (.fault err))) :
    Runs (ecmaDispatch initial opts host policy) h (construct (ctor shared r) args nt)
      {(final.set o (errorCell (r.errorProto (.native err)))) with contexts := h.contexts}
      (.error (.thrown (.object o))) :=
  installed.construct_iff.mpr (withContext_restores _ _ _ _ _ _ (run.expose_fault r fresh))

theorem Record.species_call (installed : Record r h shared access) (v : Value) :
    ∃ o, own h (ctor shared r) (.sym r.speciesSymbol) = some ⟨.accessor (some o) none,false,true⟩ ∧
      Runs (ecmaDispatch initial opts host policy) h (call (.object o) v []) h (.ok v) := by
  obtain ⟨o,_,prop,_,entry⟩ := installed.species
  exact ⟨o,prop,entry.call_iff.mpr (withContext_restores _ h (enter h r o) _ _ _
    (Runs.expose_normal r .done))⟩

end Ecma262.Runtime.BufferConstructors
