module

public import Ecma262.Runtime.TemplateAudit.Sites
public import Ecma262.Runtime.TemplateAudit.Untagged

@[expose] public section

namespace Ecma262.Runtime.TemplateAudit
open Grammar

variable {δ : Dispatch} {r : Realm} {site : TemplateSite}
  {h mid final : Heap} {obj : ObjectId} {literal : Node} {out : Outcome ObjectId}

theorem count (valid : validTemplate literal = true) (converted : templateParts literal = some parts) :
    parts.length < 2^32 := by
  unfold validTemplate at valid
  split at valid
  · exact ((LiteralBounds.early_iff converted).mp valid).1
  · contradiction

/-- A first successful visit has both actual TemplateStrings projections,
not just the number of components. Undefined is encoded only on the
cooked side. The full descriptor facts for both arrays are in Built. -/
theorem first_lookup (arrays : Arrays δ) (valid : validTemplate literal = true)
    (empty : h.templates r.identity site = none)
    (ran : Runs δ h (LiteralBounds.getTemplateObject r site literal) final out) :
    ∃ parts obj raw, templateParts literal = some parts ∧
      templateStrings literal false = some (parts.map TemplatePart.cooked) ∧
      templateStrings literal true = some (parts.map (fun p => some p.raw)) ∧
      out = .ok obj ∧ h.objects obj = none ∧ h.objects raw = none ∧
      Built r parts obj raw final ∧ final.templates = (publish h r site obj).templates ∧
      ∀ j, j ≠ obj → j ≠ raw → final.objects j = h.objects j := by
  cases converted : templateParts literal with
  | none => exact False.elim (LiteralBounds.tagged_miss empty converted ran)
  | some parts =>
    rw [LiteralBounds.getTemplateObject_eq converted] at ran
    obtain ⟨obj,raw,effects⟩ := created arrays empty (count valid converted) ran
    obtain ⟨cooked,original⟩ := LiteralBounds.paired_lists converted
    exact ⟨parts,obj,raw,rfl,cooked,original,effects⟩

/-- No execution can complete abruptly, including when a component
exceeds the String bound. On a miss with a missing component the
runtime has no derivation. On a hit the component is unnecessary. -/
theorem lookup (arrays : Arrays δ) (valid : validTemplate literal = true)
    (ran : Runs δ h (LiteralBounds.getTemplateObject r site literal) final out) :
    ∃ obj, out = .ok obj ∧ final.templates r.identity site = some obj := by
  cases seen : h.templates r.identity site with
  | some id =>
    obtain ⟨rfl,rfl⟩ := (literal_hit seen).mp ran
    exact ⟨id,rfl,seen⟩
  | none =>
    obtain ⟨_,obj,_,_,_,_,rfl,_,_,_,result,_⟩ := first_lookup arrays valid seen ran
    exact ⟨obj,rfl,by rw [result,published]⟩

/-- The lookup API used by Script translation reuses the exact same
object after an arbitrary intervening execution. No preservation
conditions on the intervening program are needed. -/
theorem subsequent (arrays : Arrays δ) (valid : validTemplate literal = true)
    (registered : h.realms r.identity = some r)
    (first : Runs δ h (LiteralBounds.getTemplateObject r site literal) mid (.ok obj))
    (between : Runs δ mid (p : Program α) final result) :
    Exact δ final (LiteralBounds.getTemplateObject r site literal) final obj := by
  obtain ⟨_,eq,published⟩ := lookup arrays valid first
  cases eq
  exact fun _ _ => literal_hit
    ((history between).cached ((history first).realms registered) published)

/-- Closure creation at a fixed source path and later function entry
recover the defining root. This holds even for a foreign caller. -/
theorem captured_site {initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy}
    (made : Runs (ecmaDispatch initial opts host policy) h
      (ordinaryFunctionCreate proto source params code strict lexicalThis env priv async
        (some path) flags) mid (.ok fn))
    (found : mid.objects fn = some cell) (slot : cell.flavor = .function slots)
    (realm : cell.realm = some r)
    (entered : Runs δ later (prepareForOrdinaryCall r fn slots target) final (.ok ctx)) :
    ∃ creator, h.contexts.head? = some creator ∧ ctx.realm = creator.realm ∧
      ctx.templateRoot = creator.templateRoot ∧ slots.site.path = path := by
  obtain ⟨creator,_,_,top,_,live,owner,kind,site⟩ := capture made
  rw [found] at live
  cases live
  rw [slot] at kind
  cases kind
  rw [realm] at owner
  obtain ⟨active,root⟩ := restore entered
  exact ⟨creator,top,active.trans (Option.some.inj owner),by rw [root,site],by rw [site]⟩

/-- Distinct visits separated by arbitrary executions. A populated
registry immediately before the second visit must have well-formed
entries. This excludes a host program that manually forges a cache
entry with a previously allocated identity. The first visit can have
been either a cache hit or a miss. -/
theorem separated_visits (arrays : Arrays δ) (valid : validTemplate literal = true)
    (registered : h.realms r.identity = some r)
    (first : Runs δ h (LiteralBounds.getTemplateObject r site literal) mid (.ok obj))
    (between : Runs δ mid (p : Program α) before result) (registry : Registry before)
    (second : Runs δ before (LiteralBounds.getTemplateObject realm other n) final (.ok target))
    (different : r.identity ≠ realm.identity ∨ site ≠ other) :
    obj ≠ target := by
  obtain ⟨_,eq,hit⟩ := lookup arrays valid first
  cases eq
  have seen : before.templates r.identity site = some obj :=
    (history between).cached ((history first).realms registered) hit
  obtain ⟨_,old⟩ := registry.complete seen
  cases current : before.templates realm.identity other with
  | some id =>
    obtain ⟨_,new⟩ := registry.complete current
    cases ((literal_hit current).mp second).2
    exact (registry.separate old new different).1
  | none =>
    cases converted : templateParts n with
    | none => exact False.elim (LiteralBounds.tagged_miss current converted second)
    | some parts =>
      rw [LiteralBounds.getTemplateObject_eq converted] at second
      rcases (obtained second).2 with ⟨present,_⟩|⟨_,fresh,_⟩
      · rw [current] at present; contradiction
      · exact (old.fresh fresh).1

/-- A second miss requires no registry invariant. Liveness alone
excludes reuse of either array allocated during the first miss, even
if arbitrary programs ran in between. -/
theorem separated_misses (arrays : Arrays δ) (valid : validTemplate literal = true)
    (empty : h.templates r.identity site = none)
    (first : Runs δ h (LiteralBounds.getTemplateObject r site literal) mid (.ok obj))
    (between : Runs δ mid (p : Program α) before result)
    (valid' : validTemplate n = true) (empty' : before.templates realm.identity other = none)
    (second : Runs δ before (LiteralBounds.getTemplateObject realm other n) final (.ok target)) :
    ∃ raw raw' parts ps, Built r parts obj raw mid ∧ Built realm ps target raw' final ∧
      Separate obj raw target raw' := by
  obtain ⟨_,_,_,_,_,_,eq,_,_,built,_⟩ := first_lookup arrays valid empty first
  obtain ⟨_,_,_,_,_,_,eq',fresh,free,built',_⟩ := first_lookup arrays valid' empty' second
  cases eq
  cases eq'
  have separate {o c} (live : mid.objects o = some c) :
      o ≠ target ∧ ∀ u, before.objects u = none → o ≠ u := by
    obtain ⟨_,now⟩ := (history between).live live
    have ne : ∀ u, before.objects u = none → o ≠ u := by
      intro u missing same
      subst u
      change before.objects _ = _ at now
      rw [missing] at now
      contradiction
    exact ⟨ne _ fresh,ne⟩
  obtain ⟨_,live,_⟩ := built.cooked
  obtain ⟨_,live',_⟩ := built.original
  exact ⟨_,_,_,_,built,built',(separate live).1,(separate live).2 _ free,
    (separate live').1,(separate live').2 _ free⟩

end Ecma262.Runtime.TemplateAudit
