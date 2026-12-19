module

public import Ecma262.Runtime.HostLayer.Fields.Loading
public import Ecma262.Runtime.HostLayer.Fields.Jobs
public import Ecma262.Runtime.ReferenceRecords.Operators
public import Ecma262.Runtime.ReferenceRecords.Dispatch
public import Ecma262.Runtime.WebCompatibility

@[expose] public section

namespace Ecma262.Runtime.HostLayer.Fields
open WebCompatibility ReferenceRecords

variable {supplied : ObjectId → Prop} {realms : Realm → Prop}
    {r : Realm} {obj : ObjectId} {h f : Heap} {δ : Dispatch} {c : Cell}

/-- IsHTMLDDA is a host mark on object identity. In a host that
implements the feature, the mark takes precedence over [[Call]].
Ordinary identity tests and the object's type are unaffected. -/
theorem observations (slots : HTMLDDA supplied realms) (observes : realms r)
    (live : h.objects obj = some c) (out : Outcome JSString) :
    let flag := r.options.web.enabled && slots.marked obj
    let spelling := if flag then lit "undefined"
      else if c.callable then lit "function" else lit "object"
    Value.toBoolean r.options.web (.object obj) = (!flag) ∧
    isLooselyEqual r.options (.object obj) .null = .done flag ∧
    isLooselyEqual r.options .null (.object obj) = .done flag ∧
    isLooselyEqual r.options (.object obj) .undefined = .done flag ∧
    isLooselyEqual r.options .undefined (.object obj) = .done flag ∧
    Value.isStrictlyEqual (.object obj) .undefined = false ∧
    Value.isStrictlyEqual (.object obj) .null = false ∧
    (Runs δ h (typeofOperand r (.value (.object obj))) f out ↔ f = h ∧ out = .ok spelling) := by
  intro flag spelling
  have eq := slots.consistent r observes obj
  refine ⟨?_,?_,?_,?_,?_,rfl,rfl,?_⟩
  · exact congrArg (fun b => !(r.options.web.enabled && b)) eq
  all_goals try exact congrArg (fun b => Eval.done (r.options.web.enabled && b)) eq
  change run δ _ _ _ _ ↔ _
  rw [run_typeof,typeOf,valueOf,ReferenceRecords.get,followed_success] <;> try simp
  change followed (success (.object obj)) (typeName r) _ _ _ ↔ _
  rw [followed_success,typeName,eq]
  unfold spelling flag
  split
  · rfl
  · rw [object_at live]
    cases c.callable <;> rfl

/-- Detection in one enabled realm witnesses that the identity came
from the host. Every observing browser realm has the same special
semantics, regardless of that realm's own [[HostDefined]] data. -/
theorem cross_realm (slots : HTMLDDA supplied realms) (one : realms r)
    {other : Realm} (two : realms other) (browser : other.browser = true)
    (detected : Value.toBoolean r.options.web (.object obj) = false) :
    supplied obj ∧ Value.toBoolean other.options.web (.object obj) = false ∧
    typeofOperand other (.value (.object obj)) = .done (lit "undefined") := by
  simp [Value.toBoolean,slots.consistent r one] at detected
  have special := slots.behavior two (slots.browsers _ two browser) detected.2
  exact ⟨slots.host _ detected.2,special.1,special.2.2.2.2.2⟩

/-- The allocator can choose any currently free identity. Therefore,
for a fixed set of marks, disjointness from every possible language
allocation is equivalent to all marked identities already being live. -/
def Reserved (slots : HTMLDDA supplied realms) (h : Heap) : Prop :=
  ∀ obj, slots.marked obj = true → ∃ cell, h.objects obj = some cell

theorem reserved_iff (slots : HTMLDDA supplied realms) (δ : Dispatch) (c : Cell) :
    Reserved slots h ↔ ∀ obj after, Runs δ h (alloc c) after (.ok obj) →
      slots.marked obj = false := by
  constructor
  · intro reserved obj after allocated
    change run δ _ _ _ _ at allocated
    rw [run_alloc] at allocated
    obtain ⟨_,fresh,_,eq⟩ := allocated
    cases eq
    apply Bool.eq_false_iff.mpr
    intro marked
    obtain ⟨_,live⟩ := reserved _ marked
    rw [fresh] at live
    contradiction
  · intro safe obj marked
    cases slot : h.objects obj with
    | some value => exact ⟨_,rfl⟩
    | none =>
      have missing := safe obj _ (.step (.alloc slot) .done)
      rw [marked] at missing
      contradiction

theorem Reserved.persists {slots : HTMLDDA supplied realms} (reserved : Reserved slots h)
    {p : Program α} {out : Outcome α} (execute : Runs δ h p f out) : Reserved slots f := by
  intro obj marked
  obtain ⟨_,live⟩ := reserved obj marked
  exact (TemplateAudit.history execute).live live

end Ecma262.Runtime.HostLayer.Fields
