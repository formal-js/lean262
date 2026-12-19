module

public import Ecma262.Runtime.ObjectPrototype.Reentry

@[expose] public section

namespace Ecma262.Runtime.ObjectPrototype
open ReferenceRecords
open ProxyAudit (Active revoker cleared)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {initial r : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h m f : Heap} {p t u o g : ObjectId}
    {c obj target : Cell} {out : Outcome Value} {b e w enum conf : Bool}
    {setter : Accessor} {v : Value}

local notation "dispatch" => ecmaDispatch initial opts host policy

/-- Finite chains of active proxies, with zero steps permitted.
The result of the test depends only on the target at the end. -/
inductive Targets (h : Heap) : ObjectId → ObjectId → Prop
  | here {o : ObjectId} : Targets h o o
  | step {p t u o : ObjectId} : Active h p t u → Targets h t o → Targets h p o

theorem Targets.test (path : Targets h p o) :
    method dispatch p .isArray h m result ↔ method dispatch o .isArray h m result := by
  induction path with
  | here => rfl
  | step live _ ih =>
    apply Iff.trans _ ih
    rw [←run_invoke,←run_invoke,run,run]
    exact live.isArray

theorem Targets.revoked (path : Targets h p o) (found : h.objects o = some c)
    (tag : c.flavor = .proxy none) (plain : c.typedArray = none) :
    Runs dispatch h (ObjectProto.stringify r (.object p)) f out ↔
      f = h ∧ out = .error (.fault .typeError) := by
  rw [object_display]
  apply no_lookup
  intro m result
  rw [path.test,←run_invoke,run]
  exact ProxyAudit.post_array found tag plain

theorem Targets.array (path : Targets h p o) (found : h.objects o = some c)
    (tag : c.flavor = .array) (plain : c.typedArray = none) :
    method dispatch p .isArray h m result ↔ m = h ∧ result = .ok true := by
  rw [path.test,←run_invoke,run,StringInstances.invoke_iff found (p := .done true) (by
    simp [ecmaDispatch,runtimeDispatch,plain,tag,objectDispatch,arrayBody])]
  exact ArrayInstances.done_iff

/-- The handler's getter for the get trap revokes this proxy. IsArray
already returned true, and the lookup continues on the saved target.
All subsequent calls to stringify fail at IsArray on that same heap. -/
theorem revoking_array
    (present : h.objects p = some obj) (active : obj.flavor = .proxy (some (t,u)))
    (plain : obj.typedArray = none) (found : h.objects u = some c)
    (tag : c.flavor = .ordinary) (bare : c.typedArray = none)
    (getter : c.base.own (key "get") = some ⟨.accessor (some g) setter,e,b⟩)
    (live : h.objects g = some (revoker r p)) (ne : g ≠ p)
    (saved : h.objects t = some target) (arr : target.flavor = .array)
    (clean : target.typedArray = none)
    (prop : target.base.own (.sym r.tagSymbol) = some ⟨.data v w,enum,conf⟩) :
    let after := cleared h g p (revoker r p) obj
    (Runs dispatch h (ObjectProto.stringify r (.object p)) f out ↔
      render (choose obj true v) after f out) ∧
    (Runs dispatch after (ObjectProto.stringify r (.object p)) f out ↔
      f = after ∧ out = .error (.fault .typeError)) := by
  intro after
  have tg : t ≠ g := by
    rintro rfl
    rw [live] at saved
    cases saved
    contradiction
  have tp : t ≠ p := by
    rintro rfl
    rw [present] at saved
    cases saved
    rw [active] at arr
    contradiction
  have read : after.objects t = some target :=
    (Heap.get_other _ _ _ _ tp).trans ((Heap.get_other _ _ _ _ tg).trans saved)
  have path : Targets h p t := .step ⟨_,present,active,plain⟩ .here
  have lookup : TemplateAudit.Exact dispatch h
      (invoke p (.get (.sym r.tagSymbol) (.object p))) after v := by
    intro final result
    rw [ProxyAudit.during_lookup present active plain found tag bare
      (k := key "get") (action := Proxy.get (.sym r.tagSymbol) (.object p)) rfl getter live ne]
    exact ProxyAudit.exact_data read (by
      simp [ecmaDispatch,runtimeDispatch,clean,arr,objectDispatch,arrayBody,ordinaryBody]) prop _ _ _
  constructor
  · rw [object_display,after_array (fun _ _ => path.array saved arr clean) present]
    simp only [followed,←run_invoke,run,show ∀ m result,
      Runs dispatch h (invoke p (.get (.sym r.tagSymbol) (.object p))) m result ↔
        m = after ∧ result = .ok v from lookup]
    grind
  · exact revoked (c := {obj with flavor := .proxy none}) (Heap.get_set ..) rfl plain

end Ecma262.Runtime.ObjectPrototype
