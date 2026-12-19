module

public import Ecma262.Runtime.Intrinsics
public import Ecma262.Runtime.JobCallback.Laws

@[expose] public section

namespace Ecma262.Runtime.WebCompatibility

/-- A host's set of identities with [[IsHTMLDDA]] must be consistent
in every realm that can observe the identity. ECMAScript allocations
are disjoint from these host-provided identities. -/
structure HTMLDDA (supplied : ObjectId → Prop) (realms : Realm → Prop) where
  marked : ObjectId → Bool
  host : ∀ o, marked o = true → supplied o
  consistent : ∀ r, realms r → ∀ o, r.options.web.hasIsHTMLDDA o = marked o
  browsers : ∀ r, realms r → r.browser = true → r.options.web.enabled = true

theorem HTMLDDA.behavior {supplied realms} (slots : HTMLDDA supplied realms)
    (present : realms r) (on : r.options.web.enabled = true) (has : slots.marked o = true) :
    Value.toBoolean r.options.web (.object o) = false ∧
    isLooselyEqual r.options (.object o) .undefined = .done true ∧
    isLooselyEqual r.options .undefined (.object o) = .done true ∧
    isLooselyEqual r.options (.object o) .null = .done true ∧
    isLooselyEqual r.options .null (.object o) = .done true ∧
    typeofOperand r (.value (.object o)) = .done (lit "undefined") := by
  have slot := (slots.consistent r present o).trans has
  simp [Value.toBoolean,isLooselyEqual,typeofOperand,getValue,readOperand,
    on,slot,pure,bind,Program.bind,Program.done]

theorem HTMLDDA.language_allocated {supplied realms} (slots : HTMLDDA supplied realms)
    (present : realms r) (allocated : ¬supplied o) :
    Value.toBoolean r.options.web (.object o) = true := by
  have missing := Bool.eq_false_iff.mpr (fun h => allocated (slots.host o h))
  simp [Value.toBoolean,slots.consistent r present,missing]

theorem global_browser (extra : LegacyBuiltins) :
    globalFunctions true extra = globalFunctions false ++
      [(lit "escape",1,.escape),(lit "unescape",1,.unescape)] := by rfl

theorem global_selective :
    globalFunctions false {unescape := true} =
      globalFunctions false ++ [(lit "unescape",1,.unescape)] := by rfl

theorem private_default (r : Realm) (other : r.browser = false)
    (o : ObjectId) (name : PrivateName) (element : PrivateElement) :
    addPrivate r o name element = (do
      let c ← read o
      if (privateElementFind c name).isSome then return ← .raise .typeError
      write o { c with privateElements := c.privateElements ++ [(name,element)] } : Program Unit) := by
  unfold addPrivate
  rw [other]
  rfl

end Ecma262.Runtime.WebCompatibility
