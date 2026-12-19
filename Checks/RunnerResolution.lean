import Ecma262.Runtime.Runner.Resolution
import Checks.ModuleResolution

namespace Checks.RunnerResolution
open Ecma262 Ecma262.Grammar Ecma262.Runtime
open Checks.ModuleResolution

/-- Missing is a successful resolution. Exhaustion and an absent graph
entry do not produce a resolution, even one marked missing. -/
theorem circular_search :
    Runner.resolve circular rootId x 4 = none ∧
    (Runner.resolve circular rootId x 5).map Subtype.val = some .missing ∧
    Runner.exported circular rootId 4 = none ∧
    (Runner.exported circular rootId 5).map Subtype.val = some [y,z] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem missing_module {g : ModuleGraph} {m : ModuleId} (absent : g m = none)
    (name : JSString) (fuel : Nat) :
    Runner.resolve g m name fuel = none ∧ Runner.exported g m fuel = none := by
  constructor
  · cases Runner.resolve g m name fuel with
    | none => rfl
    | some a => exact False.elim (unloaded_has_no_result absent name a.val a.property)
  · cases Runner.exported g m fuel with
    | none => rfl
    | some a =>
      obtain ⟨_,run⟩ := a.property
      cases run <;> simp [Runtime.ModuleResolution.namesAction,absent] at *

theorem ambiguity :
    (Runner.exported conflictGraph rootId 4).map Subtype.val = some [x,y,z] ∧
    (Runner.resolve conflictGraph rootId x 4).map Subtype.val = some .ambiguous ∧
    (Runner.resolve conflictGraph rootId y 4).map Subtype.val = some (.binding ⟨left,.named y⟩) ∧
    (Runner.resolve conflictGraph rootId moduleDefault 1).map Subtype.val = some .missing := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Both star paths eventually visit the same export. The second visit
sees the resolveSet returned by the first path. -/
theorem diamond_sets :
    (Runner.resolveFrom diamond rootId x [] 5).map Subtype.val =
      some ([(rootId,x),(left,x),(leaf,y),(right,x)],.binding ⟨leaf,.named z⟩) ∧
    (Runner.exportedFrom diamond rootId [] 5).map Subtype.val =
      some ([rootId,left,right],[x]) := by
  exact ⟨rfl,rfl⟩

theorem equal_namespace_bindings :
    (Runner.resolve namespaceGraph rootId x 4).map Subtype.val =
      some (.binding ⟨leaf,.namespaceObject⟩) := by rfl

theorem explicit_exports :
    (Runner.resolve shadowing rootId x 1).map Subtype.val =
      some (.binding ⟨rootId,.named y⟩) ∧
    (Runner.resolve shadowing rootId moduleDefault 2).map Subtype.val =
      some (.binding ⟨left,.named x⟩) ∧
    (Runner.exported shadowing rootId 4).map Subtype.val = some [x,moduleDefault] := by
  exact ⟨rfl,rfl,rfl⟩

def failedThird : ModuleGraph := fun m =>
  if m = rootId then
    some (.source {starEntries := [.star a,.star b,.star c]} both)
  else conflictGraph m

/-- The absent third module cannot affect an already ambiguous name.
Names enumeration still needs this module, as does resolving y. -/
theorem short_circuit :
    (Runner.resolve failedThird rootId x 4).map Subtype.val = some .ambiguous ∧
    Runner.resolve failedThird rootId y 10 = none ∧
    Runner.exported failedThird rootId 10 = none := by
  exact ⟨rfl,rfl,rfl⟩

def badPartition : ModuleGraph :=
  fun _ => some (.source {localEntries := [.star a]} both)

def duplicateRequest : ModuleGraph :=
  fun _ => some (.source {starEntries := [.star a]} [⟨a,left⟩,⟨a,right⟩])

theorem graph_invariants :
    Runner.resolve badPartition rootId x 10 = none ∧
    Runner.exported badPartition rootId 10 = none ∧
    Runner.resolve duplicateRequest rootId x 10 = none ∧
    Runner.exported duplicateRequest rootId 10 = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- A result obtained at any fuel agrees with all derivations, and
every derivation can itself be found at some finite fuel. -/
theorem resolution_iff {g : ModuleGraph} {m : ModuleId} {name : JSString} {result : Resolution} :
    Resolves g m name result ↔
      ∃ fuel, (Runner.resolve g m name fuel).map Subtype.val = some result := by
  constructor
  · intro run
    obtain ⟨k,ok⟩ := Runner.resolve_complete run
    exact ⟨k,by rw [ok k (Nat.le_refl _)]; rfl⟩
  · rintro ⟨fuel,h⟩
    cases found : Runner.resolve g m name fuel with
    | none => simp [found] at h
    | some a =>
      simp [found] at h
      exact h ▸ a.property

theorem names_iff {g : ModuleGraph} {m : ModuleId} {names : List JSString} :
    ExportedNames g m names ↔
      ∃ fuel, (Runner.exported g m fuel).map Subtype.val = some names := by
  constructor
  · intro run
    obtain ⟨k,ok⟩ := Runner.exported_complete run
    exact ⟨k,by rw [ok k (Nat.le_refl _)]; rfl⟩
  · rintro ⟨fuel,h⟩
    cases found : Runner.exported g m fuel with
    | none => simp [found] at h
    | some a =>
      simp [found] at h
      exact h ▸ a.property

end Checks.RunnerResolution
