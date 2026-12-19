module

public import Ecma262.Runtime.ObjectInheritance.Ordinary
public import Ecma262.Runtime.ObjectInheritance.Accessor

@[expose] public section

namespace Ecma262.Runtime.ObjectInheritance
open Invariants ReferenceRecords
open WeakConstructors (enter)
open ObjectPublic (Installed Link publicCall)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r initial : Realm} {h f : Heap} {o fn : ObjectId} {c : Cell}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {parent : Option ObjectId} {recv : Value}
local notation "δ" => ecmaDispatch initial opts host policy

theorem internal (live : h.objects o = some c)
    (route : (δ).body h.contexts o c (.setProto parent) = some (ordinarySetPrototypeOf o c parent)) :
    method δ o (.setProto parent) h f out ↔
      ∃ b, Choice host h o c parent f b ∧ out = .ok b := by
  rw [← run_invoke,run,StringInstances.invoke_iff live route]
  exact ordinary live

theorem Choice.sameStack (choice : Choice host h o c parent f b) :
    f.contexts = h.contexts := by cases choice <;> rfl

theorem Choice.refused (choice : Choice host h o c parent f false) :
    f = h := by cases choice <;> rfl

theorem parent_effect (o : ObjectId) (p : Option ObjectId) :
    changeParent δ false (.object o) (protoValue p) = attempt δ o p (.object o) := by
  cases p <;> rfl

/-- The observed result of the static call. A negative internal status
publishes a fresh TypeError in the realm of the installed method. -/
def result (host : Host) (r : Realm) (h : Heap) (o : ObjectId) (c : Cell)
    (p : Option ObjectId) (f : Heap) : Outcome Value → Prop
  | .ok v => Choice host h o c p f true ∧ v = .object o
  | .error e => Choice host h o c p h false ∧ ∃ err, h.objects err = none ∧
      f = h.set err (errorCell (r.errorProto (.native .typeError))) ∧ e = .thrown (.object err)

theorem public_ordinary (ins : Installed r h) (live : h.objects o = some c)
    (flavor : c.flavor = .ordinary) (typed : c.typedArray = none) (p : Option ObjectId) :
    Runs δ h (publicCall r (.ctor .setPrototypeOf) recv [.object o,protoValue p]) f out ↔
      result host r h o c p f out := by
  obtain ⟨fn,_,call⟩ := installed_set (initial := initial) (opts := opts)
    (host := host) (policy := policy) ins recv [.object o,protoValue p]
  rw [call]
  change ArrayPublic.observe r fn (changeParent δ false (.object o) (protoValue p)) _ _ _ ↔ _
  rw [parent_effect]
  have run (m res) : method δ o (.setProto p) (enter h r fn) m res ↔
      ∃ b, Choice host (enter h r fn) o c p m b ∧ res = .ok b := by
    apply internal (h := enter h r fn) live
    simp [ecmaDispatch,runtimeDispatch,flavor,typed,objectDispatch,ordinaryBody]
  cases out with
  | ok v =>
    simp only [ArrayPublic.observe,attempt_ok,run,result]
    constructor
    · rintro ⟨m,⟨⟨b,choice,e⟩,eq⟩,rfl⟩
      cases e
      exact ⟨choice.restore,eq⟩
    · rintro ⟨choice,rfl⟩
      refine ⟨_,⟨⟨_,choice.entered,rfl⟩,rfl⟩,?_⟩
      change f = {f with contexts := h.contexts}
      rw [← choice.sameStack]
  | error e =>
    simp only [ArrayPublic.observe,attempt_error,run,result]
    constructor
    · rintro ⟨m,t,reason,(⟨_,_,impossible⟩|⟨⟨b,choice,eq⟩,rfl⟩),pub,rfl⟩
      · contradiction
      cases eq
      cases choice.refused
      obtain ⟨err,space,rfl,result⟩ := pub
      exact ⟨choice.restore,err,space,rfl,result⟩
    · rintro ⟨choice,err,space,rfl,rfl⟩
      refine ⟨enter h r fn,(enter h r fn).set err (errorCell (r.errorProto (.native .typeError))),.fault .typeError,.inr ⟨⟨_,choice.entered,rfl⟩,rfl⟩,?_,rfl⟩
      exact ⟨err,space,rfl,rfl⟩

end Ecma262.Runtime.ObjectInheritance
