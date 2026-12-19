module

public import Ecma262.Grammar.Classes

@[expose] public section

namespace Ecma262.Grammar.Classes

theorem PropertyName.decoded_renders (choice : NumericText.Choice) (u : Units) (out : JSString) :
    (decoded u).Renders choice out ↔ u = out.val := by
  unfold decoded
  split
  · simp [Renders,Subtype.ext_iff]
  · rename_i large
    exact ⟨False.elim,fun eq => False.elim (large (eq.symm ▸ out.property))⟩

theorem hasText_decoded (u : Units) (target : JSString) :
    hasText (.decoded u) target = (u == target.val) := by
  unfold PropertyName.decoded
  split
  · apply Bool.eq_iff_iff.mpr
    simp [hasText]
  · rename_i large
    have diff : u ≠ target.val := fun eq => large (eq.symm ▸ target.property)
    exact (beq_eq_false_iff_ne.mpr diff).symm

theorem RenderList.member {choice : NumericText.Choice} {keys : List PropertyName}
    {names : List JSString} {k : PropertyName} (ok : RenderList choice keys names)
    (mem : k ∈ keys) : ∃ name ∈ names, k.Renders choice name := by
  induction keys generalizing names with
  | nil => cases mem
  | cons key keys ih =>
    cases names with
    | nil => exact False.elim ok
    | cons name names =>
      rw [RenderList] at ok
      rcases List.mem_cons.mp mem with rfl|tail
      · exact ⟨name,.head _,ok.1⟩
      · obtain ⟨n,m,r⟩ := ih ok.2 tail
        exact ⟨n,.tail _ m,r⟩

/-- No rendering may silently omit the key while retaining the other
names. This applies at every position and for every rounding choice. -/
theorem prototype_oversized {tree : Node} {u : Units} (large : 2^53 ≤ u.length)
    (mem : PropertyName.decoded u ∈ prototypeKeys tree)
    (choice : NumericText.Choice) (names : List JSString) :
    ¬ PrototypePropertyNameList choice tree names := by
  intro renders
  obtain ⟨out,_,render⟩ := RenderList.member renders mem
  have eq := (PropertyName.decoded_renders _ _ _).mp render
  exact Nat.not_lt.mpr large (eq.symm ▸ out.property)

end Ecma262.Grammar.Classes
