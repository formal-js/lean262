module

public import Ecma262.Runtime.TemplateSites.Relink
public import Ecma262.Runtime.TemplateSites.Creation

@[expose] public section

namespace Ecma262.Runtime.TemplateSites
open Grammar TemplateAudit

variable {δ : Dispatch} {r s : Realm} {ctx other : ExecutionContext} {path path' : List Nat}
  {h mid before final : Heap} {obj raw target : ObjectId} {literal node : Node}

/-- Both translated tag forms read the current template root before
evaluating the tag, even if the latter calls back into ECMAScript. -/
theorem at_tag (top : h.contexts.head? = some ctx) :
    Runs δ h (do
      let site := TemplateSite.mk (← currentContext).templateRoot path
      LiteralBounds.taggedTemplate r tag site literal subs tail : Evaluation) final out ↔
    ∃ result, callTag δ r tag (LiteralBounds.getTemplateObject r (key ctx path) literal)
      subs tail h final result ∧ out = result.map Operand.value := by
  erw [EnvironmentRecords.context_iff]
  constructor
  · rintro ⟨_,eq,ran⟩
    cases Option.some.inj (eq.symm.trans top)
    exact translated.mp ran
  · exact fun rhs => ⟨ctx,top,translated.mpr rhs⟩

/-- Realization of an uncached site with prescribed fresh identities.
The result includes both arrays' descriptors as well as registry membership. -/
theorem install (arrays : Arrays δ) (top : h.contexts.head? = some ctx)
    (registered : h.realms r.identity = some r)
    (valid : validTemplate literal = true) (converted : templateParts literal = some parts)
    (empty : h.templates r.identity (key ctx path) = none)
    (first : h.objects obj = none) (second : h.objects raw = none) (diff : raw ≠ obj) :
    ∃ ready, Runs δ h (visit r path literal) ready (.ok obj) ∧
      Built r parts obj raw ready ∧ Live ready r (key ctx path) obj := by
  obtain ⟨ready,run,built,_⟩ := create arrays empty (count valid converted) first second diff
  rw [← LiteralBounds.getTemplateObject_eq converted] at run
  exact ⟨ready,(visit_iff top).mpr run,built,live arrays valid registered run⟩

/-- Re-entry may change activation, scope, caller, and stack depth.
Only the realm identity and the parse node key are needed for a hit. -/
theorem transfer (old : Live h r (key ctx path) obj) (more : Extends (snapshot h) (snapshot before))
    (top : before.contexts.head? = some other) (realm : r.identity = s.identity)
    (same : key ctx path = key other path') :
    Exact δ before (visit s path' node) before obj := by
  have seen := (old.after more).stored
  rw [realm,same] at seen
  intro last answer
  rw [visit_iff top,literal_hit seen]

/-- For two visits, characterize equality of the returned identities.
Only the converse from equal objects to equal keys needs the Registry
invariant, to rule out aliases in the pre-existing cache. -/
theorem identity {p : Program α} (arrays : Arrays δ) (valid : validTemplate literal = true)
    (registered : h.realms r.identity = some r) (top : h.contexts.head? = some ctx)
    (first : Runs δ h (visit r path literal) mid (.ok obj))
    (between : Runs δ mid p before result) (registry : Registry before)
    (top' : before.contexts.head? = some other)
    (second : Runs δ before (visit s path' node) final (.ok target)) :
    obj = target ↔ r.identity = s.identity ∧ ctx.templateRoot = other.templateRoot ∧ path = path' := by
  rw [visit_iff top] at first
  constructor
  · intro eq
    have ne := separated_visits arrays valid registered first between registry
      ((visit_iff top').mp second)
    have same : key ctx path = key other path' := by
      exact Decidable.byContradiction fun different => ne (.inr different) eq
    exact ⟨Decidable.byContradiction fun different => ne (.inl different) eq,
      congrArg TemplateSite.root same,congrArg TemplateSite.path same⟩
  · rintro ⟨realm,root,rfl⟩
    have hit : Exact δ before (visit s path node) before obj :=
      transfer (live arrays valid registered first) (history between) top' realm
        (by simp [key,root])
    have same := ((hit _ _).mp second).2
    cases same
    rfl

end Ecma262.Runtime.TemplateSites
