module

public import Ecma262.Runtime.ModuleEarlyAuditTables
public import Ecma262.Runtime.ModuleLoading

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleEarlyAudit
open Grammar ImportAudit ModuleLoading

def matchesFor (loaded : List LoadedModuleRequest) (q : ModuleRequest) :=
  loaded.filter (fun x => moduleRequestsEqual x.toModuleRequest q)

/-- At most one entry in [[LoadedModules]] per request. Lookup uses
ModuleRequestsEqual, so reordering the attributes must not create a
second entry. This invariant does not require sorted attributes. -/
structure Cache (loaded : List LoadedModuleRequest) : Prop where
  keys : ∀ x ∈ loaded, Unique x.attributes
  one : ∀ q, (matchesFor loaded q).length ≤ 1

namespace Cache

variable {loaded final : List LoadedModuleRequest} {req q : ModuleRequest}

theorem empty : Cache [] := ⟨by simp,fun _ => Nat.zero_le _⟩

/-- The loader checks the first match. GetImportedModule requires a
singleton. On a valid cache the two implementations always agree. -/
theorem lookup (ok : Cache loaded) (q : ModuleRequest) :
    getImportedModule loaded q = target? loaded q := by
  have bound := ok.one q
  unfold matchesFor at bound
  unfold getImportedModule target?
  rw [← List.head?_filter]
  cases h : loaded.filter (fun x => moduleRequestsEqual x.toModuleRequest q) with
  | nil => rfl
  | cons x xs =>
    rw [h] at bound
    cases xs with
    | nil => rfl
    | cons => simp at bound

private theorem absent (missing : target? loaded req = none) :
    ∀ x ∈ loaded, moduleRequestsEqual x.toModuleRequest req ≠ true := by
  simp only [target?,Option.map_eq_none_iff,List.find?_eq_none] at missing
  exact missing

private theorem related (ok : Cache loaded) (keys : Unique req.attributes)
    (related : moduleRequestsEqual req q = true) (missing : target? loaded req = none) :
    matchesFor loaded q = [] := by
  obtain ⟨spec,perm⟩ := (equal_iff keys).mp related
  apply List.filter_eq_nil_iff.mpr
  intro x mem same
  have valid := ok.keys x mem
  obtain ⟨spec',perm'⟩ := (equal_iff (q := x.toModuleRequest) valid).mp same
  exact absent missing x mem ((equal_iff (q := x.toModuleRequest) valid).mpr
    ⟨spec'.trans spec.symm,perm'.trans perm.symm⟩)

private theorem add (ok : Cache loaded) (keys : Unique req.attributes)
    (missing : target? loaded req = none) (dst : ModuleId) :
    Cache (loaded ++ [⟨req,dst⟩]) := by
  constructor
  · intro x mem
    rcases List.mem_append.mp mem with prev|last
    · exact ok.keys _ prev
    · cases List.mem_singleton.mp last; exact keys
  · intro q
    by_cases equal : moduleRequestsEqual req q = true
    · have nil := ok.related keys equal missing
      unfold matchesFor at nil ⊢
      simp [List.filter_append,equal,nil]
    · have bound := ok.one q
      unfold matchesFor at bound ⊢
      simpa [List.filter_append,equal] using bound

theorem complete (ok : Cache loaded) (keys : Unique req.attributes)
    (step : recordCompletion loaded failed req result = some (final,next)) :
    Cache final ∧ getImportedModule final req = result.toOption ∧
      ∀ q dst, getImportedModule loaded q = some dst → getImportedModule final q = some dst := by
  cases result with
  | error reason =>
    unfold recordCompletion at step
    cases found : target? loaded req <;> rw [found] at step <;> try contradiction
    cases step
    exact ⟨ok,(ok.lookup req).trans found,fun _ _ h => h⟩
  | ok dst =>
    unfold recordCompletion at step
    split at step <;> try contradiction
    rename_i selected
    cases selected
    split at step <;> try contradiction
    split at step
    · rename_i same
      split at step <;> try contradiction
      rename_i eq
      cases step
      cases eq
      exact ⟨ok,(ok.lookup req).trans same,fun _ _ h => h⟩
    · rename_i missing
      cases step
      have fresh := ok.add keys missing dst
      refine ⟨fresh,?_,?_⟩
      · rw [fresh.lookup]
        have miss := List.find?_eq_none.mpr (absent missing)
        have eq : moduleRequestsEqual req req = true := (equal_iff keys).mpr ⟨rfl,.refl _⟩
        simp [target?,List.find?_append,miss,eq]
        rfl
      · intro q x hit
        rw [fresh.lookup]
        rw [ok.lookup] at hit
        unfold target? at hit ⊢
        rw [List.find?_append]
        cases h : loaded.find? (fun p => moduleRequestsEqual p.toModuleRequest q) <;>
          rw [h] at hit <;> first | contradiction | exact hit

end Cache

end Ecma262.Runtime.ModuleEarlyAudit
