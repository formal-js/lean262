module

public import Ecma262.Runtime.SourceTranslation.Generated
public import Ecma262.Runtime.SourceTranslation.Modules
public import Ecma262.Runtime.SourceRejection

@[expose] public section

namespace Ecma262.Runtime.SourceTranslation
open Grammar SourceCode Conformance

variable {p : Profile} {src : Source} {n : Node} {h : Heap} {host : Option Nat}

/-- The Script translation obligation of SourceRejection.Coverage,
restricted solely by productions in the accepted tree. -/
theorem scripts (ok : Accepted .script p.features src n) (form : Script n) :
    ∃ body, ScriptSyntax.translatedScript p.realm p.opts {annexB := p.realm.browser} n = .ok body :=
  script _ _ ok.parsed form

/-- The corresponding Module translation obligation. -/
theorem modules (ok : Accepted .module p.features src n) (form : Module n) :
    ∃ code, ModuleBody.compile p.realm n p.opts = .ok code :=
  module _ _ ok.parsed form

/-- Every accepted Script of this family can actually be stored with
its original source tree, in any heap with a free Script address. -/
theorem store_script {id : Nat} (ok : Accepted .script p.features src n) (form : Script n)
    (fresh : h.scripts id = none) :
    ∃ h', Runs p.dispatch h (parseScript p.realm (.points src) host p.opts) h' (.ok (.ok id)) ∧
      h'.scripts id = some ⟨p.realm,n,host⟩ := by
  obtain ⟨_,compiled⟩ := scripts ok form
  exact SourceRejection.scriptStored ok compiled fresh

theorem store_module {id : ModuleId} (ok : Accepted .module p.features src n) (form : Module n)
    (fresh : h.modules id = none) :
    ∃ h' code, Runs p.dispatch h (parseSourceModule p.realm (.points src) host p.opts) h' (.ok (.ok id)) ∧
      h'.modules id = some (SourceSuccess.record p.realm host n code) := by
  obtain ⟨code,compiled⟩ := modules ok form
  obtain ⟨h',run,stored⟩ := SourceRejection.moduleStored (δ := p.dispatch) (host := host)
    ok compiled fresh
  exact ⟨h',code,run,stored⟩

end Ecma262.Runtime.SourceTranslation
