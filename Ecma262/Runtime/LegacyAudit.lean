module

public import Ecma262.Runtime.LegacyAudit.Walk
public import Ecma262.Runtime.LegacyFunctions
public import Ecma262.Runtime.StatementAudit.Grammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LegacyAudit
open Grammar Grammar.SourceCode Grammar.LegacyFunctions AnnexC

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {f : Features} {src : Source} {tree : Node}

private theorem outer_names (accepted : Accepted .script f src tree) : Legal tree := by
  have checks := accepted.errors
  unfold check checkMode at checks
  have top := ((sequence_ok _ _).mp checks).2
  cases StatementAudit.source accepted.parsed with
  | empty => exact ⟨[],rfl⟩
  | @body x ts ρ us σ items =>
    let body := Node.production .ScriptBody us σ [x]
    have names : Legal body := by
      cases h : lexicallyDeclaredNames body with
      | ok ns => exact ⟨ns,h⟩
      | error err =>
        unfold body at h
        simp only [checkTopLevel,checkScope,h] at top
        contradiction
    exact names

/-- The legacy traversal itself is total on accepted scripts, regardless
of the path prefix or the host's catch exception. It does not make a
new representability assumption for names in untaken branches. -/
theorem candidates (accepted : Accepted .script f src tree) (basePath : List Nat) (caught : Bool) :
    ∃ sites, Grammar.LegacyFunctions.candidates tree basePath caught = .ok sites := by
  obtain ⟨names,h⟩ := outer_names accepted
  unfold Grammar.LegacyFunctions.candidates
  rw [h]
  exact succeeds (source accepted.parsed) (every accepted) caught basePath ⟨names,none⟩
    (by intro impossible; contradiction)

/-- A caller can skip this traversal in strict code. Even if enabled,
its only possible result is a finite list of legacy declaration sites. -/
theorem forCode (accepted : Accepted .script f src tree) :
    ∃ extra, Runtime.LegacyFunctions.forCode tree f.annexB []
      (f.annexB || f.catchVariables) = .ok extra := by
  obtain ⟨sites,h⟩ := candidates accepted [] (f.annexB || f.catchVariables)
  unfold Runtime.LegacyFunctions.forCode
  rw [h]
  cases f.annexB <;> exact ⟨_,rfl⟩

end Ecma262.Runtime.LegacyAudit
