module

public import Ecma262.Runtime.ObjectInheritance

@[expose] public section

namespace Ecma262.Runtime.ObjectPublic
open StandardObjects
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

theorem Installed.extend {r : Realm} {h f : Heap} (ins : Installed r h)
    (same : ∀ i c, h.objects i = some c → f.objects i = some c) : Installed r f := by
  obtain ⟨⟨ctor,a,kind⟩,⟨proto,b,shape⟩,methods⟩ := ins
  refine ⟨⟨_,same _ _ a,kind⟩,⟨_,same _ _ b,shape⟩,?_⟩
  intro op req
  obtain ⟨fn,field,entry⟩ := methods op req
  refine ⟨fn,?_,entry.after ?_⟩
  · have owner : f.objects (op.holder r) = h.objects (op.holder r) := by
      cases op with
      | ctor => exact (same _ _ a).trans a.symm
      | proto => exact (same _ _ b).trans b.symm
    rwa [own,owner,← own]
  · obtain ⟨_,live,_⟩ := entry.live
    exact (same _ _ live).trans live.symm

theorem Installed.fresh {r : Realm} {h : Heap} {o : ObjectId} (ins : Installed r h)
    (space : h.objects o = none) (c : Cell) : Installed r (h.set o c) := Installed.set_fresh ins space c

end Ecma262.Runtime.ObjectPublic

namespace Ecma262.Runtime.ObjectInheritance
open ReferenceRecords
open WeakConstructors (enter)
open ObjectPublic (Installed publicCall)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r initial : Realm} {h f : Heap} {o fn : ObjectId} {c : Cell}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {parent : Option ObjectId} {recv : Value}
local notation "δ" => ecmaDispatch initial opts host policy

def immutableResult (r : Realm) (h : Heap) (o : ObjectId) (same : Bool) (f : Heap)
    (out : Outcome Value) :=
  if same then f = h ∧ out = .ok (.object o)
  else ∃ err, h.objects err = none ∧
    f = h.set err (errorCell (r.errorProto (.native .typeError))) ∧
    out = .error (.thrown (.object err))

/-- The immutable-prototype exotic object tests equality and never
inspects the proposed prototype, even if that prototype is a Proxy. -/
theorem immutable_set (ins : Installed r h) (live : h.objects o = some c)
    (flavor : c.flavor = .immutablePrototype) (typed : c.typedArray = none) (p : Option ObjectId) :
    Runs δ h (publicCall r (.ctor .setPrototypeOf) recv [.object o,protoValue p]) f out ↔
      immutableResult r h o (decide (p = c.base.prototype)) f out := by
  obtain ⟨fn,_,call⟩ := installed_set (initial := initial) (opts := opts)
    (host := host) (policy := policy) ins recv [.object o,protoValue p]
  rw [call]
  change ArrayPublic.observe r fn (changeParent δ false (.object o) (protoValue p)) _ _ _ ↔ _
  rw [parent_effect]
  have check (m res) : method δ o (.setProto p) (enter h r fn) m res ↔
      m = enter h r fn ∧ res = .ok (decide (p = c.base.prototype)) := by
    rw [← run_invoke,run,StringInstances.invoke_iff (h := enter h r fn) live
      (p := .done (decide (p = c.base.prototype))) (by
        simp [ecmaDispatch,runtimeDispatch,flavor,typed,objectDispatch,immutableBody])]
    exact ArrayInstances.done_iff
  cases out <;> simp only [ArrayPublic.observe,attempt_ok,attempt_error,check] <;> by_cases eq : p = c.base.prototype <;>
    simp [immutableResult,eq,
      CollectionAbrupt.Published,and_assoc]
  · constructor
    · rintro ⟨_,⟨id,space,rfl,eq⟩,rfl⟩
      exact ⟨id,space,rfl,eq⟩
    · rintro ⟨id,space,rfl,eq⟩
      exact ⟨_,⟨id,space,rfl,eq⟩,rfl⟩
  · exact and_comm

end Ecma262.Runtime.ObjectInheritance
