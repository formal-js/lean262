module

public import Ecma262.Runtime.Installation.Escapes
public import Ecma262.Runtime.Installation.Grammar
public import Ecma262.Runtime.Installation.Profiles
public import Ecma262.Runtime.SourceRejection
public import Ecma262.Runtime.RealmStages

@[expose] public section

namespace Ecma262.Runtime.Installation
open Grammar Conformance RealmStages

theorem generated_local (cfg : Config) : Follow.Local cfg := by
  intro nt r ρ part suffix rule enabled sub binding
  unfold allowedUse
  split
  · exact binding rfl
  · exact noIdentityLetter rule enabled sub
  · exact noTemplateOctal rule sub
  · exact rule
  · exact fun mod => .inr (module_rule rule mod)
  · exact fun mod => .inr (module_rule rule mod)
  · exact fun mod => .inr (module_rule rule mod)
  · exact html_disabled rule

theorem grammar : GrammarRestrictions {} := restrictions generated_local

/-- Construct the installation obligation from the actual initializer.
The only source-wide premise concerns ambiguity and translation of all
accepted syntax. All syntax-extension checks use the generated grammar. -/
theorem standard (web : r.browser = true → r.options.web.enabled = true)
    (coverage : SourceRejection.Coverage (profile r web))
    (run : Bootstrapped r h {} .concurrent a b)
    (owner : RealmAudit.Index.AllOwned r b.heap)
    (modules : b.heap.modules = fun _ => none) (scripts : b.heap.scripts = fun _ => none)
    (checked : test r b.heap = true) :
    Conformance.Installation (profile r web) {} (stageDispatch r) none h b.heap := by
  refine ⟨grammar,fun _ _ _ _ _ => Iff.rfl,run.run,optional web owner checked,?_⟩
  exact SourceRejection.sourceSupport coverage {} (run.free ⟨b.next⟩ (Nat.le_refl _))
    (congrFun scripts 0) (congrFun modules ⟨0⟩)

end Ecma262.Runtime.Installation
