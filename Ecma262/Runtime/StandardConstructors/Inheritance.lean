module

public import Ecma262.Runtime.StandardConstructors.Dispatch

@[expose] public section

namespace Ecma262.Runtime.StandardConstructors
open StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {k : Kind} {r caller : Realm} {h mid final : Heap} {o nt proto : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}

def inside (h : Heap) (r : Realm) (k : Kind) : Heap :=
  {h with contexts := context r k :: h.contexts}

def restore (h after : Heap) : Heap := {after with contexts := h.contexts}

theorem Installed.pushed (live : Installed r h k) : Installed r (inside h r k) k :=
  ⟨live.function,live.back⟩

theorem Installed.prototype (live : Installed r h k) :
    Runs (ecmaDispatch caller opts host policy) h
      (get (k.ctor r) (key "prototype")) h (.ok (.object (k.prototype r))) := by
  obtain ⟨c,found,tag,_,_,_,_,link⟩ := live.function
  let fn := k.ctor r
  refine .step (response := .ok (.object (k.prototype r))) (h' := h)
    (.invoke found (body := ordinaryGet fn (key "prototype") (.object fn)) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody,fn]
  refine .step (.invoke found (body := .done (c.base.own (key "prototype"))) ?_ .done) ?_
  · simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody]
  rw [link];exact .done

theorem Installed.lookup (live : Installed r h k) (fallback : Realm → ObjectId) :
    Runs (ecmaDispatch caller opts host policy) h
      (getPrototypeFromConstructor r (k.ctor r) fallback) h (.ok (k.prototype r)) :=
  Runs.bind_normal live.prototype .done

theorem Installed.constructor (live : Installed r h k) :
    Runs δ h (isConstructor (.object (k.ctor r))) h (.ok true) := by
  obtain ⟨c,found,_,_,_,enabled,_⟩ := live.function
  refine .step (.read found) ?_
  simp only [Program.bind,enabled]
  exact .done

/-- The heritage check succeeds for all five constructors, including
BigInt. It returns the two actual parents for the derived class. -/
theorem Installed.parents (live : Installed r h k) (classRealm : Realm) :
    Runs (ecmaDispatch caller opts host policy) h
      (ClassDefinition.superclassParents classRealm (.object (k.ctor r))) h
        (.ok ⟨some (k.prototype r),k.ctor r⟩) := by
  apply Runs.bind_normal live.constructor
  apply Runs.bind_normal live.prototype
  exact .done

theorem Installed.new (live : Installed r h k) (args : List Value)
    (run : Runs (ecmaDispatch caller opts host policy) (inside h r k)
      (create r nt args k) final (.ok o)) :
    Runs (ecmaDispatch caller opts host policy) h
      (construct (k.ctor r) args (some nt)) (restore h final) (.ok o) :=
  (live.construct_iff args nt).mpr (withContext_restores _ _ _ _ _ _ (run.expose_normal r))

theorem Installed.called (live : Installed r h k) (recv : Value) (args : List Value)
    (run : Runs (ecmaDispatch caller opts host policy) (inside h r k)
      (convert r args k) final (.ok v)) :
    Runs (ecmaDispatch caller opts host policy) h
      (call (.object (k.ctor r)) recv args) (restore h final) (.ok v) :=
  (live.call_iff recv args).mpr (withContext_restores _ _ _ _ _ _ (run.expose_normal r))

theorem Installed.bigint_throw (live : Installed r h .bigint) (fresh : h.objects o = none)
    (target : ObjectId) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (construct r.bigintConstructor args (some target))
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object o))) := by
  have err : Runs (ecmaDispatch caller opts host policy) (inside h r .bigint)
      (create r target args .bigint) (inside h r .bigint) (.error (.fault .typeError)) := .done
  exact (live.construct_iff args target).mpr
    (withContext_restores _ _ _ _ _ _ (err.expose_fault r fresh))

def finishSuper (r : Realm) (obj : ObjectId) : Program Value := do
  let (i,.function f) ← getThisEnvironment | required none
  let _ ← bindThisValue i (.object obj)
  initializeInstanceElements r obj f.functionObject
  return .object obj

variable {start before after : Heap} {args : Arguments} {actual : List Value} {derived : Realm}

/-- NewTarget and the superclass are retrieved before the argument
effects. The superclass is tested after those effects. The returned
instance is the one bound to this and passed to element initialization. -/
theorem Installed.super_success (live : Installed r h k)
    (ntRun : Runs δ start getNewTarget before (.ok (.object nt)))
    (ctorRun : Runs δ before getSuperConstructor mid (.ok (.object (k.ctor r))))
    (argRun : Runs δ mid args h (.ok actual))
    (built : Runs δ h (construct (k.ctor r) actual (some nt)) after (.ok o))
    (init : Runs δ after (finishSuper derived o) final result) :
    Runs δ start (superCall derived args) final result := by
  apply Runs.bind_normal ntRun
  apply Runs.bind_normal ctorRun
  apply Runs.bind_normal argRun
  apply Runs.bind_normal live.constructor
  simp only [ite_true]
  apply Runs.bind_normal (show Runs δ h (requireObject (.object (k.ctor r))) h (.ok (k.ctor r)) from .done)
  exact Runs.bind_normal built init

theorem Installed.bigint_super (live : Installed r h .bigint)
    (ntRun : Runs (ecmaDispatch caller opts host policy) start getNewTarget before (.ok (.object nt)))
    (ctorRun : Runs (ecmaDispatch caller opts host policy) before getSuperConstructor mid
      (.ok (.object r.bigintConstructor)))
    (argRun : Runs (ecmaDispatch caller opts host policy) mid args h (.ok actual))
    (fresh : h.objects o = none) (derived : Realm) :
    Runs (ecmaDispatch caller opts host policy) start (superCall derived args)
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object o))) := by
  apply Runs.bind_normal ntRun
  apply Runs.bind_normal ctorRun
  apply Runs.bind_normal argRun
  apply Runs.bind_normal live.constructor
  simp only [ite_true]
  apply Runs.bind_normal (show Runs (ecmaDispatch caller opts host policy) h (requireObject (.object r.bigintConstructor)) h (.ok r.bigintConstructor) from .done)
  exact Runs.bind_abrupt (live.bigint_throw fresh nt actual)

end Ecma262.Runtime.StandardConstructors
