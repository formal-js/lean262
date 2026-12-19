module

public import Ecma262.Runtime.EnvironmentRecords.Effects

@[expose] public section

namespace Ecma262.Runtime.EnvironmentRecords

/-- Search the names of the current class in list order. A description
is compared as a String, while the result retains the full identity. -/
inductive First (name : JSString) : List PrivateName → PrivateName → Prop
  | head (same : p.description = name) : First name (p :: rest) p
  | later (other : p.description ≠ name) (tail : First name rest q) :
      First name (p :: rest) q

theorem first_iff {names : List PrivateName} :
    names.find? (·.description == name) = some p ↔ First name names p := by
  induction names with
  | nil => constructor <;> intro h <;> cases h
  | cons a rest ih =>
    by_cases same : a.description = name
    · simp only [List.find?_cons,same,beq_self_eq_true,Option.some.injEq]
      constructor
      · rintro rfl; exact .head same
      · intro result; cases result <;> first | rfl | contradiction
    · have diff : (a.description == name) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp same)
      simp only [List.find?_cons,diff,ih]
      constructor
      · exact First.later same
      · intro result; cases result <;> first | assumption | contradiction

/-- ResolvePrivateIdentifier recurs only when no name in this class
matches. There is no case for a missing name at the null sentinel. -/
inductive PrivateLookup (name : JSString) : PrivateEnv → PrivateName → Prop
  | here (hit : First name names p) : PrivateLookup name (.scope parent names) p
  | outer (miss : ∀ p ∈ names, p.description ≠ name)
      (next : PrivateLookup name parent p) : PrivateLookup name (.scope parent names) p

theorem private_iff : PrivateEnv.resolve name env = some p ↔ PrivateLookup name env p := by
  induction env with
  | root => constructor <;> intro h <;> cases h
  | scope parent names ih =>
    have absent : names.find? (·.description == name) = none ↔
        ∀ x ∈ names, x.description ≠ name := by simp only [List.find?_eq_none,beq_iff_eq,ne_eq]
    rw [PrivateEnv.resolve]
    constructor
    · cases found : names.find? (·.description == name) with
      | some q =>
        intro eq
        cases eq
        exact .here (first_iff.mp found)
      | none => exact fun h => .outer (absent.mp found) (ih.mp h)
    · intro result
      cases result with
      | here hit => rw [first_iff.mpr hit]; rfl
      | outer miss next => rw [absent.mpr miss,ih.mpr next]; rfl

theorem fresh_private (outer : PrivateEnv) (name : JSString) :
    (PrivateEnv.create outer).resolve name = outer.resolve name := rfl

theorem private_reference_iff :
    Runs δ h (makePrivateReference base name) after out ↔
      ∃ ctx env p, h.contexts.head? = some ctx ∧ ctx.privateEnv = some env ∧
        PrivateLookup name env p ∧ after = h ∧
        out = .ok (⟨.property base (.inr p) none,true⟩ : Reference) := by
  simp only [makePrivateReference,bind,context_iff,required_iff,private_iff]
  constructor
  · rintro ⟨ctx,head,env,slot,p,found,rest⟩
    cases rest
    exact ⟨ctx,env,p,head,slot,found,rfl,rfl⟩
  · rintro ⟨ctx,env,p,head,slot,found,rfl,rfl⟩
    exact ⟨ctx,head,env,slot,p,found,.done⟩

end Ecma262.Runtime.EnvironmentRecords
