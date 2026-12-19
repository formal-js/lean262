module

public import Ecma262.Runtime.FormattingProof.Spelling

@[expose] public section

namespace Ecma262.Runtime.NumberFormat

def ScientificLayout (ds : Units) (f : Nat) (e : Int) (out : Units) : Prop :=
  ∃ leading, (if f = 0 then leading = ds else SplitPoint ds 1 f leading) ∧
    ∃ exponentDigits, Spells e.natAbs exponentDigits ∧
      out = leading ++ [101,if e < 0 then 45 else 43] ++ exponentDigits

theorem scientific_iff {ds : Units} (len : ds.length = f+1) (e : Int) (out : Units) :
    ScientificLayout ds f e out ↔ out = scientific ds f e := by
  simp only [ScientificLayout,spells_iff,exists_eq_left,
    split_iff (show ds.length = 1+f by omega),scientific]
  split <;> simp

theorem from_parts (m : Magnitude) (f : Nat) (P : Units → Int → Prop) :
    (∃ ds e, Significand m f ds e ∧ P ds e) ↔ P (parts m f).1 (parts m f).2 := by
  simp only [parts_iff]
  generalize parts m f = pair
  obtain ⟨ds,e⟩ := pair
  simp [and_assoc]

/-- toExponential for a supplied fraction count. -/
def ExponentialLayout (m : Magnitude) (f : Nat) (out : Units) : Prop :=
  ∃ ds e, Significand m f ds e ∧ ScientificLayout ds f e out

theorem exponential_layout_iff (m : Magnitude) (f : Nat) (out : Units) :
    ExponentialLayout m f out ↔ out = exponentialUnits m f := by
  unfold ExponentialLayout
  rw [from_parts]
  exact scientific_iff (parts_bounds m f).1 _ _

/-- The fixed branch uses a split into exactly e+1 and p-(e+1)
digits when 0 ≤ e < p-1, and leading zeros when -6 ≤ e < 0. -/
def PrecisionLayout (m : Magnitude) (p : Nat) (out : Units) : Prop :=
  ∃ ds e, Significand m (p-1) ds e ∧
    if e < -6 ∨ e ≥ p then ScientificLayout ds (p-1) e out
    else if e = (p:Int)-1 then out = ds
    else if e ≥ 0 then SplitPoint ds (e.toNat+1) (p-(e.toNat+1)) out
    else out = [48,46] ++ List.replicate (-(e+1)).toNat 48 ++ ds

theorem precision_layout_iff (m : Magnitude) (p : Nat) (positive : 1 ≤ p) (out : Units) :
    PrecisionLayout m p out ↔ out = precisionUnits m p := by
  have len := (parts_bounds m (p-1)).1
  unfold PrecisionLayout precisionUnits
  rw [from_parts]
  generalize parts m (p-1) = pair at *
  obtain ⟨ds,e⟩ := pair
  dsimp only at *
  split
  · exact scientific_iff len _ _
  · split
    · rfl
    · split
      · exact split_iff (by omega)
      · rw [show (-(e+1)).toNat = (e+1).natAbs by omega]

/-- With an omitted count, all and only the permitted shortest decimal
choices are available. No tie breaker is imposed in this branch. -/
def ShortestLayout (m : Magnitude) (out : Units) : Prop :=
  ∃ s f e, roundTrips m s f e ∧ (∀ s' f' e', roundTrips m s' f' e' → f ≤ f') ∧
    ∃ ds, Spells s ds ∧ ScientificLayout ds f e out

theorem shortest_layout_iff (m : Magnitude) (out : Units) :
    ShortestLayout m out ↔ ∃ w : Number.Numeral, w.Shortest decimal m ∧
      out = scientific (digits decimal w.s) (w.k-1) (w.n-1) := by
  constructor
  · rintro ⟨s,f,e,ok,mini,ds,writes,fmt⟩
    have shortest := (shortest_iff m s f e).mp ⟨ok,mini⟩
    rw [(spells_iff s ds).mp writes] at fmt
    have len : (digits decimal s).length = f+1 := shortest.1.length
    refine ⟨_,shortest,?_⟩
    simp only [Nat.add_sub_cancel,Int.add_sub_cancel]
    exact (scientific_iff len _ _).mp fmt
  · rintro ⟨w,ok,rfl⟩
    have hk : 1 ≤ w.k := ok.1.1
    have len : (digits decimal w.s).length = (w.k-1)+1 := by
      rw [ok.1.length,Nat.sub_add_cancel hk]
    have shortest := (shortest_iff m w.s (w.k-1) (w.n-1)).mpr (by
      rw [Int.sub_add_cancel,Nat.sub_add_cancel hk]
      exact ok)
    exact ⟨_,_,_,shortest.1,shortest.2,_,spells_digits _,(scientific_iff len _ _).mpr rfl⟩

end Ecma262.Runtime.NumberFormat
