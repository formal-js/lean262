module

public import Ecma262.Runtime.FormattingProof.Layout

@[expose] public section

namespace Ecma262.Runtime.NumberFormat

/-- The shortest-decimal command realizes precisely the choices in
toExponential when the count is omitted and the magnitude is positive. -/
theorem shortest_runs_iff (δ : Dispatch) (h : Heap) (m : Magnitude) (out : Units) :
    Runs δ h (shortestExponential m) h (.ok out) ↔ ShortestLayout m out := by
  constructor
  · intro run
    cases run with
    | step cmd tail =>
      rename_i response
      cases response with
      | error err => cases tail
      | ok w =>
        cases tail
        exact (shortest_layout_iff _ _).mpr ⟨w.val,w.property,rfl⟩
  · rintro ⟨s,f,e,ok,mini,ds,writes,layout⟩
    rw [(spells_iff _ _).mp writes] at layout
    have len : (digits decimal s).length = f+1 := ((roundTrips_iff _ _ _ _).mp ok).length
    rw [(scientific_iff len _ _).mp layout]
    exact shortest_runs δ h m s f e ok mini

theorem shortest_total (δ : Dispatch) (h : Heap) (m : Magnitude) (positive : m ≠ 0) :
    ∃ out, Runs δ h (shortestExponential m) h (.ok out) := by
  obtain ⟨w,ok⟩ := Number.Numeral.shortest_exists decimal m positive
  exact ⟨_,(shortest_runs_iff _ _ _ _).mpr ((shortest_layout_iff _ _).mpr ⟨w,ok,rfl⟩)⟩

/-- The string-construction command succeeds with the specified units,
without any heap change. -/
theorem string_runs (δ : Dispatch) (h : Heap) (us : Units) (fits : us.length < 2^53) :
    Runs δ h (buildString us) h (.ok ⟨us,fits⟩) := .step (.string fits) .done

theorem fixed_string (δ : Dispatch) (h : Heap) (neg : Bool) (m : Magnitude) (f : Nat)
    (ok : f ≤ 100) (small : Number.ticks m < 10^21 * Number.scale) :
    ∃ s : JSString, Runs δ h (buildString (sign neg m ++ fixedUnits m f)) h (.ok s) ∧
      s.val.length ≤ 123 ∧ ∃ ds, s.val = sign neg m ++ ds ∧ FixedLayout m f ds := by
  have bound := fixed_bounded neg m f ok small
  exact ⟨_,string_runs δ h _ (Nat.lt_of_le_of_lt bound (by decide)),bound,
    _,rfl,(fixed_layout_iff _ _ _).mpr rfl⟩

theorem exponential_string (δ : Dispatch) (h : Heap) (neg : Bool) (m : Magnitude) (f : Nat)
    (ok : f ≤ 100) :
    ∃ s : JSString, Runs δ h (buildString (sign neg m ++ exponentialUnits m f)) h (.ok s) ∧
      s.val.length ≤ 108 ∧ ∃ ds, s.val = sign neg m ++ ds ∧ ExponentialLayout m f ds := by
  have bound := exponential_bounded neg m f ok
  exact ⟨_,string_runs δ h _ (Nat.lt_of_le_of_lt bound (by decide)),bound,
    _,rfl,(exponential_layout_iff _ _ _).mpr rfl⟩

theorem precision_string (δ : Dispatch) (h : Heap) (neg : Bool) (m : Magnitude) (p : Nat)
    (lower : 1 ≤ p) (ok : p ≤ 100) :
    ∃ s : JSString, Runs δ h (buildString (sign neg m ++ precisionUnits m p)) h (.ok s) ∧
      s.val.length ≤ 108 ∧ ∃ ds, s.val = sign neg m ++ ds ∧ PrecisionLayout m p ds := by
  have bound := precision_bounded neg m p lower ok
  exact ⟨_,string_runs δ h _ (Nat.lt_of_le_of_lt bound (by decide)),bound,
    _,rfl,(precision_layout_iff _ _ lower _).mpr rfl⟩

theorem shortest_string (δ : Dispatch) (h : Heap) (neg : Bool) (m : Magnitude)
    (positive : m ≠ 0) (out : Units) (ok : ShortestLayout m out) :
    ∃ s : JSString, Runs δ h (buildString (sign neg m ++ out)) h (.ok s) ∧
      s.val = sign neg m ++ out ∧ s.val.length ≤ 24 := by
  obtain ⟨w,valid,rfl⟩ := (shortest_layout_iff _ _).mp ok
  have bound := shortest_bounded neg m positive valid
  exact ⟨_,string_runs δ h _ (Nat.lt_of_le_of_lt bound (by decide)),rfl,bound⟩

theorem fallback_string (δ : Dispatch) (h : Heap) (neg : Bool) (m : Magnitude)
    (ok : Number.ToString (.finite false m) decimal out) :
    ∃ s : JSString, Runs δ h (buildString (sign neg m ++ out.val)) h (.ok s) ∧
      s.val = sign neg m ++ out.val ∧ s.val.length ≤ 26 := by
  have bound := fallback_bounded neg m ok
  exact ⟨_,string_runs δ h _ (Nat.lt_of_le_of_lt bound (by decide)),rfl,bound⟩

end Ecma262.Runtime.NumberFormat
