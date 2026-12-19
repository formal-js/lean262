import Ecma262.Runtime.TemplateAudit
import Checks.CallAudit

namespace Checks.TemplateAudit
open Ecma262 Ecma262.Runtime Ecma262.Grammar Ecma262.Runtime.TemplateAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {r s : Realm} {site : TemplateSite} {h mid final : Heap} {obj raw : ObjectId}
  {ctx : ExecutionContext}

def invalidText := Template.literal true Template.invalid

/-- A real cache miss for an invalid escape. The cooked value is
undefined, the raw value has two code units and the raw link is hidden.
Both arrays are non-extensible and both lengths are non-writable. -/
theorem invalid_escape (empty : h.templates r.identity site = none) (first : h.objects obj = none)
    (second : h.objects raw = none) (diff : raw ≠ obj) :
    ∃ ready c b, Runs (ecmaDispatch r) h (LiteralBounds.getTemplateObject r site invalidText)
        ready (.ok obj) ∧
      ready.objects obj = some c ∧ ready.objects raw = some b ∧
      c.base.extensible = false ∧ b.base.extensible = false ∧
      c.base.own lengthKey = some (ArrayInstances.lengthProp 1 false) ∧
      b.base.own lengthKey = some (ArrayInstances.lengthProp 1 false) ∧
      c.base.own (key "0") = some (data .undefined true) ∧
      b.base.own (key "0") = some (data (.string (lit "\\x")) true) ∧
      c.base.own rawKey = some (data (.object raw) false) ∧ b.base.own rawKey = none := by
  rw [invalidText,LiteralBounds.getTemplateObject_eq Template.invalid_cooked_preserves_raw]
  obtain ⟨ready,run,⟨_,⟨c,live,ok⟩,⟨b,live',ok'⟩⟩,_⟩ :=
    create (parts := [⟨none,lit "\\x"⟩]) (ecma r {} {} none) empty (by decide) first second diff
  have zero : Ordinary.arrayIndex (key "0") = some 0 := by decide +kernel
  exact ⟨ready,c,b,run,live,live',ok.nonextensible,ok'.nonextensible,
    ok.ok.shape.length,ok'.ok.shape.length,ok.index _ _ zero,ok'.index _ _ zero,
    by simpa using ok.other _ raw_not_length raw_not_index,
    by simpa using ok'.other _ raw_not_length raw_not_index⟩

/-- Even if the non-callable tag cannot receive a call, the template
object has already been published when the first substitution throws. -/
theorem failed_first_tag (registered : h.realms r.identity = some r)
    (empty : h.templates r.identity site = none) (first : h.objects obj = none)
    (second : h.objects raw = none) (diff : raw ≠ obj) (e : Value) :
    let ps := [Template.empty,Template.empty]
    ∃ ready, Runs (ecmaDispatch r) h (taggedTemplate r (.done (.value .null)) site ps
        [.fail (.thrown e)] true) ready (.error (.thrown e)) ∧
      Built r ps obj raw ready ∧
      Exact (ecmaDispatch r) ready (getTemplateObject r site ps) ready obj := by
  intro ps
  obtain ⟨ready,run,built,_⟩ :=
    create (parts := ps) (ecma r {} {} none) empty (by decide) first second diff
  obtain ⟨failure,again⟩ := abrupt_substitution (fn := .null) (tail := true)
    (subs := [.fail (.thrown e)]) (e := .thrown e) registered run (.done (h := ready))
  exact ⟨ready,failure,built,again⟩

theorem repeated_literal (registered : h.realms r.identity = some r)
    (first : Runs (ecmaDispatch r) h (LiteralBounds.getTemplateObject r site invalidText)
      mid (.ok obj)) (work : Runs (ecmaDispatch r) mid (p : Program α) final out) :
    Runs (ecmaDispatch r) final (LiteralBounds.getTemplateObject r site invalidText) last answer ↔
      last = final ∧ answer = .ok obj :=
  subsequent (ecma r {} {} none) Template.invalid_only_tagged.1 registered first work _ _

/-- Two fragments translated from the same tagged expression at
different child positions cannot share either array. -/
theorem siblings (reg : Registry h) (base : List Nat) (ne : i ≠ j)
    (first : Runs (ecmaDispatch r) h (getTemplateObject r
      ⟨ctx.templateRoot,CallAudit.exprSite ++ i :: base⟩ [CallAudit.dollar]) mid (.ok obj))
    (second : Runs (ecmaDispatch r) mid (getTemplateObject r
      ⟨ctx.templateRoot,CallAudit.exprSite ++ j :: base⟩ [CallAudit.dollar]) final (.ok other)) :
    obj ≠ other := by
  have diff : TemplateSite.mk ctx.templateRoot (CallAudit.exprSite ++ i :: base) ≠
      ⟨ctx.templateRoot,CallAudit.exprSite ++ j :: base⟩ :=
    fun eq => paths base _ _ ne (congrArg TemplateSite.path eq)
  obtain ⟨_,_,_,_,sep⟩ :=
    distinct (ecma r {} {} none) reg (by decide) (by decide) first second (.inr diff)
  exact sep.1

theorem foreign_realm (reg : Registry h) (ne : r.identity ≠ s.identity)
    (first : Runs (ecmaDispatch r) h (getTemplateObject r site [CallAudit.dollar]) mid (.ok obj))
    (second : Runs (ecmaDispatch r) mid (getTemplateObject s site [CallAudit.dollar]) final (.ok other)) :
    ∃ x y, HasPair final r.identity site obj x ∧ HasPair final s.identity site other y ∧
      Separate obj x other y :=
  distinct (ecma r {} {} none) reg (by decide) (by decide) first second (.inl ne)

end Checks.TemplateAudit
