module

public import Ecma262.Runtime.ViewConstructorsInstallation
public import Ecma262.Runtime.BufferConstructors.Inheritance

@[expose] public section

namespace Ecma262.Runtime.ViewConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

open StandardObjects
open WeakConstructors (Entry wrap active enter)

variable {initial r : Realm} {h mid final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host}
  {o : ObjectId} {args : List Value} {nt : Option ObjectId} {recv : Value}

theorem Installed.call_iff (installed : Installed r h) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object (r.dataViewConstructor)) recv args) final out ↔
    Runs (ecmaDispatch initial opts host policy) h (wrap r (r.dataViewConstructor) (.raise .typeError)) final out := by
  rw [installed.constructor.call_iff]
  rfl

theorem Installed.reject_call (installed : Installed r h) (fresh : h.objects o = none)
    (recv : Value) (args : List Value) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object (r.dataViewConstructor)) recv args)
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object o))) := by
  apply installed.call_iff.mpr
  exact withContext_restores _ h ((enter h r (r.dataViewConstructor)).set o
    (errorCell (r.errorProto (.native .typeError)))) _ _ _
    (Runs.expose_fault r (kind := .typeError) .done fresh)

theorem Installed.construct_iff (installed : Installed r h) :
    Runs (ecmaDispatch initial opts host policy) h (construct (r.dataViewConstructor) args nt) final out ↔
    Runs (ecmaDispatch initial opts host policy) h (wrap r (r.dataViewConstructor)
      (dataViewConstructor r (some (nt.getD (r.dataViewConstructor))) args)) final out := by
  obtain ⟨c,found,owner,tag,_,enabled,_⟩ := installed.constructor.live
  apply StringInstances.invoke_iff found
  simp only [ecmaDispatch,runtimeDispatch,tag,builtinBody,owner,enabled,ite_true,Option.bind_some]
  rfl

theorem Installed.constructed (installed : Installed r h)
    (run : Runs (ecmaDispatch initial opts host policy) (enter h r (r.dataViewConstructor))
      (dataViewConstructor r (some (nt.getD (r.dataViewConstructor))) args) final (.ok o)) :
    Runs (ecmaDispatch initial opts host policy) h (construct (r.dataViewConstructor) args nt)
      {final with contexts := h.contexts} (.ok o) :=
  installed.construct_iff.mpr (withContext_restores _ _ _ _ _ _ (run.expose_normal r))

theorem Installed.prototype (installed : Installed r h) (stack : ContextStack) :
    let current := {h with contexts := stack}
    Runs (ecmaDispatch initial opts host policy) current (get (r.dataViewConstructor) (key "prototype"))
      current (.ok (.object (r.dataViewProto))) := by
  intro current
  obtain ⟨c,found,_,tag,_⟩ := installed.constructor.live
  have prop := installed.forward
  simp only [own,found,Option.bind_some] at prop
  have seen : current.objects (r.dataViewConstructor) = some c := found
  refine .step (.invoke seen
    (body := ordinaryGet (r.dataViewConstructor) (key "prototype") (.object (r.dataViewConstructor))) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody]
  · refine .step (.invoke seen (body := .done (some (constant.data (.object (r.dataViewProto)))))
      ?_ .done) .done
    simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody,prop]

theorem Installed.direct (installed : Installed r h) :
    let current := enter h r (r.dataViewConstructor)
    Runs (ecmaDispatch initial opts host policy) current
      (getPrototypeFromConstructor r (r.dataViewConstructor) (fun owner => owner.dataViewProto))
      current (.ok (r.dataViewProto)) :=
  Runs.bind_normal (installed.prototype (active r (r.dataViewConstructor) :: h.contexts)) .done

theorem Installed.heritage (installed : Installed r h) (caller : Realm) :
    Runs (ecmaDispatch initial opts host policy) h
      (ClassDefinition.superclassParents caller (.object (r.dataViewConstructor))) h
      (.ok ⟨some (r.dataViewProto),r.dataViewConstructor⟩) := by
  obtain ⟨_,found,_,_,_,enabled,_⟩ := installed.constructor.live
  refine .step (.read found) ?_
  simp only [enabled,ite_true,Program.bind,Bind.bind,pure,Program.done]
  exact Runs.bind_normal (installed.prototype h.contexts) .done

open ReferenceRecords in
theorem Installed.super_call {caller : Realm} {arguments : Arguments} {start : Heap}
    {env : EnvId} {frame : FunctionEnv} {target : ObjectId}
    (installed : Installed r start)
    (scope : EnvironmentRecords.CurrentThis h env (.function frame))
    (nt : frame.newTarget = some target)
    (superclass : method (ecmaDispatch initial opts host policy) frame.functionObject .getProto
      h mid (.ok (some (r.dataViewConstructor))))
    (actual : Runs (ecmaDispatch initial opts host policy) mid arguments start (.ok args))
    (action : followed
      (run (ecmaDispatch initial opts host policy) (wrap r (r.dataViewConstructor)
        (dataViewConstructor r (some target) args)))
      (initializeThis (ecmaDispatch initial opts host policy) caller) start final out) :
    Runs (ecmaDispatch initial opts host policy) h (superCall caller arguments) final out := by
  obtain ⟨c,found,_,_,_,enabled,_⟩ := installed.constructor.live
  change run _ _ _ _ _
  rw [run_superCall]
  refine .inl ⟨h,.object target,⟨env,frame,scope,rfl,by simp [nt]⟩,?_⟩
  rw [fromTarget]
  refine .inl ⟨mid,.object (r.dataViewConstructor),⟨_,_,scope,.inl ⟨_,_,superclass,rfl,rfl⟩⟩,?_⟩
  refine .inl ⟨start,args,actual,.inl ⟨start,true,
    .inl ⟨start,c,⟨_,found,rfl,rfl⟩,rfl,by rw [enabled]⟩,?_⟩⟩
  rcases action with ⟨later,o,made,init⟩|⟨err,raised,eq⟩
  · exact .inl ⟨later,o,Conventions.method_iff.mp
      ((installed.construct_iff (nt := some target)).mpr made),init⟩
  · exact .inr ⟨err,Conventions.method_iff.mp
      ((installed.construct_iff (nt := some target)).mpr raised),eq⟩


theorem Installed.fault (installed : Installed r h) (fresh : final.objects o = none)
    (run : Runs (ecmaDispatch initial opts host policy) (enter h r (r.dataViewConstructor))
      (dataViewConstructor r (some (nt.getD (r.dataViewConstructor))) args)
      final (.error (.fault err))) :
    Runs (ecmaDispatch initial opts host policy) h (construct (r.dataViewConstructor) args nt)
      {(final.set o (errorCell (r.errorProto (.native err)))) with contexts := h.contexts}
      (.error (.thrown (.object o))) :=
  installed.construct_iff.mpr (withContext_restores _ _ _ _ _ _ (run.expose_fault r fresh))


def filled (p : ObjectId) (b : DataViewSlots) : Cell :=
  {base := Ordinary.create (some p),dataView := some b}

variable {fn : ObjectId} {v : Value} {b : DataViewSlots}
/-- Lookup on an instance traverses to the ordinary prototype.
Accessor calls receive the instance itself as their receiver. -/
theorem Installed.inherited (installed : Installed r h)
    (live : mid.objects o = some (filled (r.dataViewProto) b))
    (same : mid.objects (r.dataViewProto) = h.objects (r.dataViewProto))
    {k : Key} {arity : Option Nat}
    (data : own h (r.dataViewProto) k = some (BufferConstructors.memberProperty arity fn))
    (action : Runs (ecmaDispatch initial opts host policy) mid (BufferConstructors.propertyResult o arity fn) final (.ok v)) :
    Runs (ecmaDispatch initial opts host policy) mid (get o k) final (.ok v) := by
  obtain ⟨pc,seen,flavor,untyped,_⟩ := installed.ordinary
  simp only [own,seen,Option.bind_some] at data
  refine .step (.invoke live (body := ordinaryGet o k (.object o)) rfl ?_) .done
  refine .step (.invoke live (body := .done none) rfl .done) ?_
  refine .step (.invoke live (body := .done (some (r.dataViewProto))) rfl .done) ?_
  refine .step (.invoke (same.trans seen) (body := ordinaryGet (r.dataViewProto) k (.object o)) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,untyped,ordinaryBody]
  refine .step (.invoke (same.trans seen) (body := .done (some (BufferConstructors.memberProperty arity fn))) ?_ .done) ?_
  · simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,untyped,ordinaryBody,data]
  cases arity <;> exact action

theorem Installed.distinct (installed : Installed r h) (fresh : h.objects o = none) :
    r.dataViewProto ≠ o := by
  obtain ⟨_,found,_⟩ := installed.ordinary
  rintro rfl; rw [found] at fresh; contradiction



theorem method_iff {op : DataViewMethod} {label : JSString} {len : Nat}
    (entry : Entry r h fn (.dataView op) label len false) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object fn) recv args) final out ↔
    Runs (ecmaDispatch initial opts host policy) h
      (wrap r fn (dataViewMethod r op recv args)) final out := entry.call_iff

theorem invoke_ok {op : DataViewMethod} {label : JSString} {len : Nat}
    (entry : Entry r h fn (.dataView op) label len false)
    (body : Runs (ecmaDispatch initial opts host policy) (enter h r fn)
      (dataViewMethod r op recv args) final (.ok v)) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object fn) recv args)
      {final with contexts := h.contexts} (.ok v) :=
  (method_iff entry).mpr (withContext_restores _ h _ _ _ _ (body.expose_normal r))

theorem invoke_fault {op : DataViewMethod} {label : JSString} {len : Nat}
    (entry : Entry r h fn (.dataView op) label len false) (fresh : final.objects o = none)
    (body : Runs (ecmaDispatch initial opts host policy) (enter h r fn)
      (dataViewMethod r op recv args) final (.error (.fault err))) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object fn) recv args)
      {(final.set o (errorCell (r.errorProto (.native err)))) with contexts := h.contexts}
      (.error (.thrown (.object o))) :=
  (method_iff entry).mpr (withContext_restores _ h _ _ _ _ (body.expose_fault r fresh))

theorem Installed.method {op : DataViewMethod} {n : Nat} (installed : Installed r h)
    (live : mid.objects o = some (filled r.dataViewProto b))
    (same : ∀ j, h.objects j ≠ none → mid.objects j = h.objects j)
    (ordinary : arity op = some n) :
    ∃ fn label, Runs (ecmaDispatch initial opts host policy) mid (get o (.str op.name))
      mid (.ok (.object fn)) ∧ Entry r mid fn (.dataView op) label n false := by
  obtain ⟨m,label,prop,_,entry⟩ := installed.methods op
  obtain ⟨_,found,_⟩ := installed.ordinary
  rw [ordinary] at prop entry
  obtain ⟨_,atFn,_⟩ := entry.live
  exact ⟨m,label,installed.inherited live (same _ (by simp [found])) prop .done,
    entry.after (same _ (by simp [atFn]))⟩

end Ecma262.Runtime.ViewConstructors
