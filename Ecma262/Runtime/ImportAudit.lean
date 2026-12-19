module

public import Ecma262.Runtime.ImportAudit.Errors
public import Ecma262.Runtime.SourceRejection

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ImportAudit
open Grammar SourceCode ScriptSyntax
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {tree : Node} {src : Source} {r : Realm} {opts : Options}
    {δ : Dispatch} {h final : Heap} {id : ModuleId} {host : Option Nat}

structure Imports (tree : Node) (rs : List Raw) (m : ModuleSyntax) : Prop where
  syntaxTree : Module tree rs
  parsed : moduleSyntax tree = .ok m
  inOrder : records rs = .ok m.imports
  distinct : (importedLocalNames m.imports).Nodup
  requests : Requests m
  retained : Retained tree rs m

theorem Module.imports (layout : Module tree rs)
    (checked : checkTopLevel .module tree = .ok ()) (stat : moduleSyntax tree = .ok m) :
    Imports tree rs m :=
  let ⟨entries,nd⟩ := layout.names checked stat
  ⟨layout,stat,entries,nd,layout.requests stat,layout.retained stat⟩

/-- The module grammar's duplicate-key check and duplicate imported
local check also rule out acceptance when another item precedes or follows. -/
theorem rejects (layout : Module tree rs) (bad : records rs = .error e) :
    ¬ Accepted .module features src tree := by
  intro ok
  obtain ⟨_,stat,_⟩ := validateNames (topLevel ok)
  rw [(layout.names (topLevel ok) stat).1] at bad
  contradiction

theorem duplicate_locals (layout : Module tree rs) (read : records rs = .ok es)
    (bad : ¬(importedLocalNames es).Nodup) : ¬ Accepted .module features src tree := by
  intro ok
  obtain ⟨_,stat,_⟩ := validateNames (topLevel ok)
  obtain ⟨parsed,nd⟩ := layout.names (topLevel ok) stat
  cases Except.ok.inj (read.symm.trans parsed)
  exact bad nd

private theorem entries {body : ModuleBody.Code}
    (translated : ModuleBody.compile r tree opts = .ok body) :
    moduleSyntax tree = .ok body.entries := by
  simp only [ModuleBody.compile,Bind.bind,Except.bind,pure,Except.pure] at translated
  repeat' split at translated
  all_goals first | contradiction | cases translated; assumption

/-- Every successful source module parse stores the checked imports.
Includes mixed modules with arbitrary statements and exports. -/
theorem success (run : Runs δ h (parseSourceModule r text host opts) final (.ok (.ok id))) :
    h.modules id = none ∧ ∃ tree rs m,
      Accepted .module (sourceFeatures r opts) text.pointsOf tree ∧ Imports tree rs m ∧
      final.modules id = some {realm := r,hostDefined := host, code := .source tree m (ModuleBody.containsAwait tree)} := by
  obtain ⟨tree,body,ok,compiled,fresh,stored⟩ := SourceSuccess.source_module run
  obtain ⟨rs,layout⟩ := fromText ok.parsed
  exact ⟨fresh,tree,rs,body.entries,ok,layout.imports (topLevel ok) (entries compiled),stored⟩

/-- The converse for all accepted import-only sources: compilation and
storage at any available address, with no translation hypothesis. -/
theorem store (ok : Accepted .module (sourceFeatures r opts) src tree)
    (only : Only tree) (fresh : h.modules id = none) (δ : Dispatch) (host : Option Nat) :
    ∃ rs m final, Imports tree rs m ∧ ModuleBody.compile r tree opts = .ok (code r tree m) ∧
      Runs δ h (parseSourceModule r (.points src) host opts) final (.ok (.ok id)) ∧
      final.modules id = some {realm := r,hostDefined := host, code := .source tree m (ModuleBody.containsAwait tree)} := by
  obtain ⟨rs,layout⟩ := fromText ok.parsed
  obtain ⟨m,stat,compiled⟩ := layout.compile only (topLevel ok) r opts
  obtain ⟨final,run,stored⟩ := SourceRejection.moduleStored (δ := δ) (host := host) ok compiled fresh
  exact ⟨rs,m,final,layout.imports (topLevel ok) stat,compiled,run,stored⟩

end Ecma262.Runtime.ImportAudit
