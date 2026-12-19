module

public import Ecma262.Grammar.Summary.References

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Summary
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384

def listed (n : NT) : Bool := !(resolve n).locations.isEmpty
def rows (n : NT) : List Rule := (resolve n).rules

private theorem forward (p : Part) :
    (entries p).zipIdx.all (fun r => (resolve r.1).locations.contains (p,r.2)) = true := by
  cases p <;> decide +kernel

private theorem backward (n : NT) :
    (resolve n).locations.all (fun slot => (entries slot.1)[slot.2]? == some n) = true := by
  cases n <;> rfl

/-- Both directions use the actual section and position, including
the repeated reference to AwaitExpression across two sections. -/
theorem location {p : Part} {i : Nat} {n : NT} :
    (p,i) ∈ (resolve n).locations ↔ (entries p)[i]? = some n := by
  constructor
  · intro h
    exact eq_of_beq (List.all_eq_true.mp (backward n) _ h)
  · intro h
    have loc : (n,i) ∈ (entries p).zipIdx := List.mem_zipIdx_iff_getElem?.mpr h
    exact List.contains_iff_mem.mp (List.all_eq_true.mp (forward p) _ loc)

theorem listed_iff {n : NT} : listed n = true ↔ ∃ p, n ∈ entries p := by
  simp only [listed,Bool.not_eq_true',List.isEmpty_eq_false_iff]
  constructor
  · intro nonempty
    obtain ⟨⟨p,i⟩,h⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨p,List.mem_of_getElem? (location.mp h)⟩
  · rintro ⟨p,h⟩
    obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp h
    exact List.ne_nil_of_mem (location.mpr slot)

theorem repeated (n : NT) :
    ((resolve n).locations.length > 1) ↔ n = .AwaitExpression := by
  cases n <;> decide

theorem nonempty (n : NT) : !(rows n).isEmpty = listed n := by cases n <;> rfl

/-- Calls and token tests are both checked, also inside optional
parts. The fixed words embedded in lookahead are terminal alphabets. -/
def uses (names : NT → Bool) : Atom → Bool
  | .call n _ | .token n _ => names n
  | .opt a => uses names a
  | _ => true

abbrev supported := uses listed

theorem closure (n : NT) : (rows n).all (fun r => r.rhs.all supported) = true := by
  cases n <;> rfl

end Ecma262.Grammar.Summary
