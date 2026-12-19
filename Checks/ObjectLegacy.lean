import Ecma262.Runtime.ObjectLegacy

namespace Checks.ObjectLegacy
open Ecma262 Ecma262.Runtime
open ObjectLegacy ReferenceRecords Conformance OptionalFeatures
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {r initial : Realm} {h m a b z : Heap} {o f g s p : ObjectId} {δ : Dispatch}
  {c box fn : Cell} {k : Key} {v name : Value} {e : Abrupt} {getter : Bool}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- Boxing is retained on an invalid accessor, before key coercion. -/
example (fresh : h.objects o = none) :
    Runs dispatch h (ObjectProto.legacyDefine r getter (.boolean true) name .undefined)
      (h.set o {base := Ordinary.create (some r.booleanProto),primitive := some (.boolean true)})
      (.error (.fault .typeError)) :=
  non_callable (o := o) ⟨_,fresh,rfl,rfl⟩ ⟨rfl,rfl⟩

example (found : h.objects f = some fn) (yes : fn.callable = true)
    (fails : convert δ r name h m (.error e)) :
    Runs δ h (ObjectProto.legacyDefine r getter (.object o) name (.object f)) m (.error e) := by
  change run δ _ _ _ _
  rw [run_define,define_error]
  exact .inr ⟨h,o,⟨rfl,rfl⟩,.inr ⟨f,fn,rfl,found,yes,.inl fails⟩⟩

example (found : h.objects f = some fn) (yes : fn.callable = true)
    (key : convert δ r name h m (.ok k))
    (refused : method δ o (.defineOwn k (descriptor false f)) m z (.ok false)) :
    Runs δ h (ObjectProto.legacyDefine r false (.object o) name (.object f)) z
      (.error (.fault .typeError)) := by
  change run δ _ _ _ _
  rw [run_define,define_error]
  exact .inr ⟨h,o,⟨rfl,rfl⟩,.inr ⟨f,fn,rfl,found,yes,.inr ⟨m,k,key,.inr ⟨refused,rfl⟩⟩⟩⟩

/-- A symbol-keyed definition replaces a getter on a configurable
accessor, keeps the setter and updates enumerability. -/
example (live : h.objects o = some c) (tag : c.flavor = .ordinary) (plain : c.typedArray = none)
    (current : c.base.own (.sym sym) = some ⟨.accessor (some g) (some s),false,true⟩)
    (found : h.objects f = some fn) (yes : fn.callable = true) :
    let final := h.set o (put true f (.sym sym) c)
    TemplateAudit.Exact dispatch h
      (ObjectProto.legacyDefine r true (.object o) (.symbol sym) (.object f)) final .undefined ∧
    (put true f (.sym sym) c).base.own (.sym sym) = some ⟨.accessor (some f) (some s),true,true⟩ ∧
    TemplateAudit.Exact dispatch final
      (ObjectProto.legacyLookup r false (.object o) (.symbol sym)) final (.object s) := by
  have ok : allowed c.base (.sym sym) = true := by rw [allowed,current]
  obtain ⟨run,_,setter⟩ := read_back (δ := dispatch)
    (ObjectIntegrity.standard tag plain o) live found yes ok true r
  rw [current] at setter
  refine ⟨run,?_,setter⟩
  simp [ObjectLegacy.put,Ordinary.put,current,replacement,other]

/-- A non-configurable accessor cannot be redefined even with its
original function, since the new descriptor asks for configurable. -/
example (live : h.objects o = some c) (tag : c.flavor = .ordinary) (plain : c.typedArray = none)
    (current : c.base.own k = some ⟨.accessor none (some f),true,false⟩)
    (found : h.objects f = some fn) (yes : fn.callable = true) :
    Runs dispatch h (ObjectProto.legacyDefine r false (.object o) (keyValue k) (.object f))
      z out ↔ z = h ∧ out = .error (.fault .typeError) := by
  rw [ordinary_define (ObjectIntegrity.standard tag plain o) live found yes,allowed,current]
  exact Iff.rfl

/-- First own data or a missing accessor shadows a parent accessor. -/
example (live : h.objects o = some c) (tag : c.flavor = .ordinary) (plain : c.typedArray = none)
    (found : c.base.own k = some ⟨.data v true,false,true⟩) :
    TemplateAudit.Exact dispatch h (ObjectProto.legacyLookup r getter (.object o) (keyValue k))
      h .undefined := shadow (ObjectIntegrity.standard tag plain o) live found getter

example (live : h.objects o = some c) (tag : c.flavor = .ordinary) (plain : c.typedArray = none)
    (found : c.base.own k = some ⟨.accessor none (some s),false,false⟩) :
    TemplateAudit.Exact dispatch h (ObjectProto.legacyLookup r true (.object o) (keyValue k))
      h .undefined := shadow (ObjectIntegrity.standard tag plain o) live found true

/-- On an ordinary miss the inherited descriptor is consulted. -/
example (live : h.objects o = some c) (tag : c.flavor = .ordinary) (plain : c.typedArray = none)
    (absent : c.base.own k = none) (parent : c.base.prototype = some p)
    (seen : h.objects p = some box) (kind : box.flavor = .ordinary) (bare : box.typedArray = none)
    (found : box.base.own k = some ⟨.accessor none (some s),false,false⟩) :
    TemplateAudit.Exact dispatch h (ObjectProto.legacyLookup r false (.object o) (keyValue k))
      h (.object s) := by
  intro last out
  rw [inherit_lookup (ObjectIntegrity.standard tag plain o) live absent parent]
  exact shadow (ObjectIntegrity.standard kind bare p) seen found false _ _

/-- A prototype trap may return the same identity in a different heap.
Revisiting it must perform a new GetOwnProperty. -/
example (key : convert δ r name h a (.ok k))
    (miss : method δ o (.own k) a b (.ok none))
    (again : method δ o .getProto b m (.ok (some o)))
    (read : method δ o (.own k) m z (.ok (some ⟨.accessor (some g) none,false,false⟩))) :
    Runs δ h (ObjectProto.legacyLookup r true (.object o) name) z (.ok (.object g)) := by
  change run δ _ _ _ _
  rw [run_lookup,lookup_ok]
  exact ⟨h,o,a,k,⟨rfl,rfl⟩,key,.next miss again (.found read)⟩

example (miss : method δ o (.own k) h b (.ok none))
    (fail : method δ o .getProto b z (.error e)) :
    Runs δ h (ObjectProto.legacyLookup r getter (.object o) (keyValue k)) z (.error e) :=
  direct.mpr (.prototypeError miss fail)

example {profile : Profile} {api : Option LocaleAPI}
    (sem : preservesSemantics profile δ api) (ok : OptionalProperties profile h)
    (seen : Present h profile.realm.objectProto (lit "__lookupGetter__")) :
    Ready δ profile.realm h (.define false) :=
  (ObjectLegacy.collective sem ok (.lookup true)).mp seen _

end Checks.ObjectLegacy
