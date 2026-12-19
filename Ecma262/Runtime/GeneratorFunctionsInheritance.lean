module

public import Ecma262.Runtime.GeneratorFunctionsExecution

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.GeneratorFunctions
open StringInstances (Query invoke_iff)
open GeneratorDefinitionAudit (prototype)
open StandardObjects (own)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {caller r owner : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {s : FunctionSlots} {h : Heap} {fn g proto parent : ObjectId}
    {mode : Bool} {stmt : Statement} {k : Key} {v : Value} {text : JSString}

private theorem inherits {c : Cell} {recv : Value}
    (live : h.objects g = some c) (ordinary : c.flavor = .ordinary) (notTyped : c.typedArray = none)
    (absent : c.base.own k = none) (link : c.base.prototype = some parent)
    (read : Query (ecmaDispatch caller opts host policy) h (invoke parent (.get k recv)) v) :
    Query (ecmaDispatch caller opts host policy) h (invoke g (.get k recv)) v := by
  let δ := ecmaDispatch caller opts host policy
  have methods {α} (m : Method α) :=
    RegExpInstances.ecma caller opts host policy h.contexts g c m ordinary notTyped
  have desc : Query δ h (invoke g (.own k)) none := by
    have d := methods (.own k)
    rw [ordinaryBody,absent] at d
    exact fun _ _ => (invoke_iff live d).trans (Query.done _ _ _ _ _)
  have base : Query δ h (invoke g .getProto) (some parent) := by
    have d := methods .getProto
    rw [ordinaryBody,link] at d
    exact fun _ _ => (invoke_iff live d).trans (Query.done _ _ _ _ _)
  intro final out
  rw [invoke_iff (p := ordinaryGet g k recv) live (methods (.get k recv))]
  exact desc.bind_iff.trans (base.bind_iff.trans (read final out))

private theorem through {w e b : Bool} (layout : Family r h mode)
    (blank : h.objects proto = some (prototype r mode))
    (found : own h (r.generatorProto mode) k = some ⟨.data v w,e,b⟩) (recv : Value) :
    Query (ecmaDispatch caller opts host policy) h (invoke proto (.get k recv)) v := by
  obtain ⟨c,live,plain,_,_,_,_,notTyped,_⟩ := layout.iteratorProto
  unfold own at found
  rw [live] at found
  change c.base.own k = _ at found
  let o := r.generatorProto mode
  have methods {α} (m : Method α) :=
    RegExpInstances.ecma caller opts host policy h.contexts o c m plain notTyped
  have desc : Query (ecmaDispatch caller opts host policy) h
      (invoke o (.own k)) (some ⟨.data v w,e,b⟩) := by
    have d := methods (.own k)
    rw [ordinaryBody,found] at d
    exact fun _ _ => (invoke_iff live d).trans (Query.done _ _ _ _ _)
  apply inherits blank rfl rfl rfl rfl
  intro final out
  rw [invoke_iff (p := ordinaryGet o k recv) live (methods (.get k recv))]
  exact desc.bind_iff.trans (Query.done _ _ _ _ _)

/-- No own constructor is installed on the new per-function prototype.
An ordinary Get finds the shared generator function prototype, distinct
from the newly created function. -/
theorem Instance.backlink (inst : Instance h fn owner s parent text proto r)
    (layout : Family r h s.asynchronous) :
    own h proto (key "constructor") = none ∧ r.generatorFunctionProto s.asynchronous ≠ fn ∧
    Query (ecmaDispatch caller opts host policy) h (get proto (key "constructor"))
      (.object (r.generatorFunctionProto s.asynchronous)) := by
  refine ⟨?_,?_,through (w := false) (e := false) (b := true) layout inst.fresh layout.ctor _⟩
  · unfold own
    rw [inst.fresh]
    rfl
  · intro eq
    obtain ⟨_,found,_,no,_⟩ := layout.functionProto
    obtain ⟨_,live,_,_,yes,_⟩ := inst.live
    rw [eq] at found
    cases found.symm.trans live
    cases yes.symm.trans no

/-- Follow both ordinary links preserving the original receiver. The
assumptions concern the actual heap at lookup, as the intermediate
prototype and its ancestors can be modified by script. -/
theorem Suspended.method (state : Suspended h g mode proto stmt)
    (blank : h.objects proto = some (prototype r mode)) (layout : Family r h mode)
    (op : GeneratorMethod) (args : List Value) :
    let δ := ecmaDispatch caller opts host policy
    ∃ method, own h (r.generatorProto mode) (.str (methodName op)) =
        some (StandardObjects.Attributes.data {} (.object method)) ∧
      ∀ after out, Runs δ h (invokeValue caller (.object g) (.str (methodName op)) args) after out ↔
        Runs δ h (PromiseAudit.active r method
          (if mode then asyncGeneratorMethod r op (.object g) (argument args 0)
           else generatorMethod r op (.object g) (argument args 0))) after out := by
  intro δ
  obtain ⟨method,found,call⟩ := layout.method_call (caller := caller) (opts := opts)
    (host := host) (policy := policy) op (.object g) args
  have read : Query δ h (invoke g (.get (.str (methodName op)) (.object g))) (.object method) :=
    inherits state.instanceCell rfl rfl rfl rfl
      (through (w := true) (e := false) (b := true) layout blank found _)
  exact ⟨method,found,fun after out => read.bind_iff.trans (call after out)⟩

end Ecma262.Runtime.GeneratorFunctions
