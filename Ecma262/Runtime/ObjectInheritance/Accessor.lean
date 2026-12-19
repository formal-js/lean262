module

public import Ecma262.Runtime.ObjectInheritance.Effects
public import Ecma262.Runtime.OptionalFeatures.Methods

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectInheritance
open ReferenceRecords OperatorsAudit OptionalFeatures
open WeakConstructors (enter)
open CollectionAbrupt (expose_error)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r initial : Realm} {h f : Heap} {obj g s : ObjectId} {c : Cell}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {v proto : Value} {args : List Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

def name := key "__proto__"

def field (g s : ObjectId) : Property :=
  ⟨.accessor (some g) (some s),false,true⟩

private theorem access {fn : ObjectId} {op : ObjectProtoMethod} {sem : Effect Value}
    (active : Invokes dispatch r h fn op)
    (body : run dispatch (objectProtoMethod r op v args) = sem) :
    Runs dispatch h (call (.object fn) v args) f out ↔
      ArrayPublic.observe r fn sem h f out := by
  rw [active,GlobalAudit.restored,← body]
  cases out with
  | ok v => simp only [BufferConstructors.exposed_ok,ArrayPublic.observe,enter,WeakConstructors.active,run]
  | error e =>
    simp only [expose_error,ArrayPublic.observe,enter,WeakConstructors.active,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

theorem own (found : h.objects r.objectProto = some c)
    (flavor : c.flavor = .immutablePrototype) (typed : c.typedArray = none)
    (prop : c.base.own name = some (field g s)) :
    TemplateAudit.Exact dispatch h (invoke r.objectProto (.own name)) h (some (field g s)) := by
  intro f out
  rw [StringInstances.invoke_iff found (p := .done (some (field g s))) (by
    simp [ecmaDispatch,runtimeDispatch,flavor,typed,objectDispatch,immutableBody,ordinaryBody,prop])]
  exact ArrayInstances.done_iff

theorem read_iff (found : h.objects r.objectProto = some c)
    (flavor : c.flavor = .immutablePrototype) (typed : c.typedArray = none)
    (prop : c.base.own name = some (field g s)) (entry : Invokes dispatch r h g .getProto) :
    Runs dispatch h (invoke r.objectProto (.get name v)) f out ↔
      ArrayPublic.observe r g (inspect dispatch r v) h f out := by
  have seen := own (initial := initial) (opts := opts) (host := host) (policy := policy)
    found flavor typed prop
  rw [StringInstances.invoke_iff found (p := ordinaryGet r.objectProto name v) (by
    simp [ecmaDispatch,runtimeDispatch,flavor,typed,objectDispatch,immutableBody,ordinaryBody])]
  simp only [ordinaryGet,Bind.bind,ProxyAudit.exact_bind seen]
  exact access (args := []) (v := v) entry run_get

theorem write_iff (found : h.objects r.objectProto = some c)
    (flavor : c.flavor = .immutablePrototype) (typed : c.typedArray = none)
    (prop : c.base.own name = some (field g s)) (entry : Invokes dispatch r h s .setProto) :
    Runs dispatch h (invoke r.objectProto (.set name proto v)) f out ↔
      followed (ArrayPublic.observe r s (changeParent dispatch true v proto))
        (fun _ => success true) h f out := by
  have seen := own (initial := initial) (opts := opts) (host := host) (policy := policy)
    found flavor typed prop
  rw [StringInstances.invoke_iff found (p := ordinarySet r.objectProto name proto v) (by
    simp [ecmaDispatch,runtimeDispatch,flavor,typed,objectDispatch,immutableBody,ordinaryBody])]
  simp only [ordinarySet,Bind.bind,ProxyAudit.exact_bind seen]
  change run _ (Program.bind (call (.object s) v [proto]) (fun _ => Program.done true)) _ _ _ ↔ _
  rw [run_bind]
  have same : run dispatch (call (.object s) v [proto]) h =
      ArrayPublic.observe r s (changeParent dispatch true v proto) h := by
    funext last result
    exact propext (access (v := v) (args := [proto]) entry run_setter)
  simp only [run_done,followed,same]

/-- Inherited access from any receiver. The setter ignores its own
normal return value. OrdinarySet returns true in that case. -/
theorem inherited (ins : ObjectPublic.Installed r h) (both : Both dispatch r h) :
    ∃ g s, StandardObjects.own h r.objectProto name = some (field g s) ∧
      (∀ v f out, Runs dispatch h (invoke r.objectProto (.get name v)) f out ↔
        ArrayPublic.observe r g (inspect dispatch r v) h f out) ∧
      (∀ v proto f out, Runs dispatch h (invoke r.objectProto (.set name proto v)) f out ↔
        followed (ArrayPublic.observe r s (changeParent dispatch true v proto))
          (fun _ => success true) h f out) := by
  obtain ⟨c,found,flavor,typed⟩ := ins.prototype
  obtain ⟨g,s,⟨cell,seen,prop⟩,_,_,getter,setter⟩ := both
  cases found.symm.trans seen
  refine ⟨g,s,?_,fun _ _ _ => read_iff found flavor typed prop getter,
    fun _ _ _ _ => write_iff found flavor typed prop setter⟩
  rw [StandardObjects.own,found,Option.bind_some]
  exact prop

end Ecma262.Runtime.ObjectInheritance
