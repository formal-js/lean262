module

public import Ecma262.NumberRendering.Bounds

@[expose] public section

namespace Ecma262.Number

/-- Every permitted shortest significand fits into an ECMAScript String,
including the sign of a negative finite argument. -/
def Numeral.Shortest.output {w : Numeral} (h : w.Shortest b m) (nz : m ≠ 0) (neg : Bool) :
    JSString :=
  ⟨(if neg then [45] else []) ++ w.format b,by
    have small := h.format_length nz
    cases neg <;> simp <;> omega⟩

theorem Numeral.Shortest.realizes {w : Numeral} (h : w.Shortest b m) (nz : m ≠ 0) (neg : Bool) :
    ToString (.finite neg m) b (h.output nz neg) := by
  simp only [ToString]
  rw [ite_eq_right nz]
  exact ⟨w,h.1,h.2,rfl⟩

/-- Totality of Number::toString for every binary64 value and every
radix 2 through 36. All shortest choices remain available. -/
theorem ToString.total (x : Number) (b : Radix) : ∃ out, ToString x b out := by
  cases x with
  | nan => exact ⟨⟨[78,97,78],by decide⟩,rfl⟩
  | inf neg =>
    exact ⟨⟨(if neg then [45] else []) ++ [73,110,102,105,110,105,116,121],
      by cases neg <;> decide⟩,rfl⟩
  | finite neg m =>
    by_cases zero : m = 0
    · exact ⟨⟨[48],by decide⟩,by simp [ToString,zero]⟩
    · obtain ⟨w,h⟩ := Numeral.shortest_exists b m zero
      exact ⟨_,h.realizes zero neg⟩

/-- A bound on *all* permitted results, regardless of significand choice. -/
theorem ToString.length_le (h : ToString x b out) : out.val.length ≤ 1132 := by
  cases x with
  | nan => rw [show out.val = [78,97,78] from h]; decide
  | inf neg => unfold ToString at h; rw [h]; cases neg <;> decide
  | finite neg m =>
    simp only [ToString] at h
    split at h
    · rw [h]; decide
    next nz =>
      obtain ⟨w,rep,minimal,eq⟩ := h
      have bound := Numeral.Shortest.format_length ⟨rep,minimal⟩ nz
      rw [eq]
      cases neg <;> simp <;> omega

theorem ToString.decimal_length_le (h : ToString x decimal out) : out.val.length ≤ 25 := by
  cases x with
  | nan => rw [show out.val = [78,97,78] from h]; decide
  | inf neg => unfold ToString at h; rw [h]; cases neg <;> decide
  | finite neg m =>
    simp only [ToString] at h
    split at h
    · rw [h]; decide
    next nz =>
      obtain ⟨w,rep,minimal,eq⟩ := h
      have bound := Numeral.Shortest.decimal_format_length ⟨rep,minimal⟩ nz
      rw [eq]
      cases neg <;> simp <;> omega

end Ecma262.Number
