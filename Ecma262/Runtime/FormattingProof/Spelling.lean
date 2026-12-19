module

public import Ecma262.Runtime.FormattingProof.Lengths

@[expose] public section

namespace Ecma262.Runtime.NumberFormat

/-- Decimal positional notation with no leading zeroes. A single zero
is allowed, while a longer representation must start with a nonzero part. -/
inductive Spells : Nat → Units → Prop where
  | digit {n : Nat} (lt : n < 10) : Spells n [⟨48+n,by omega⟩]
  | append {q r : Nat} (pos : 0 < q) (lt : r < 10) (front : Spells q ds) :
      Spells (10*q+r) (ds ++ [⟨48+r,by omega⟩])

theorem digit_ascii {d : Fin 36} (lt : d.val < 10) :
    digit d = ⟨48+d.val,by omega⟩ := by
  apply Fin.ext
  simp only [digit]
  rw [ite_eq_left lt]

theorem digits_single {n : Nat} (lt : n < 10) :
    digits decimal n = [⟨48+n,by omega⟩] := by
  rw [digits,dite_eq_left (show n < decimal.val from lt)]
  rw [digit_ascii (by change n%10 < 10; omega)]
  simp [decimal,Nat.mod_eq_of_lt lt]

theorem digits_append {q r : Nat} (pos : 0 < q) (lt : r < 10) :
    digits decimal (10*q+r) = digits decimal q ++ [⟨48+r,by omega⟩] := by
  rw [digits,dite_eq_right (show ¬10*q+r < decimal.val by change ¬_ < 10; omega)]
  rw [digit_ascii (by change (10*q+r)%10 < 10; omega)]
  simp [decimal,Nat.mul_add_div (by decide : 0 < 10),Nat.div_eq_of_lt lt,
    Nat.mod_eq_of_lt lt]

theorem spells_digits (n : Nat) : Spells n (digits decimal n) := by
  by_cases first : n < 10
  · rw [digits_single first]
    exact .digit first
  · have q : 0 < n/10 := by omega
    have r : n%10 < 10 := by omega
    have eq := Spells.append q r (spells_digits (n/10))
    rw [← digits_append q r,Nat.div_add_mod] at eq
    exact eq
termination_by n
decreasing_by omega

theorem spells_iff (n : Nat) (ds : Units) : Spells n ds ↔ ds = digits decimal n := by
  constructor
  · intro h
    induction h with
    | digit lt => exact (digits_single lt).symm
    | append pos lt _ ih => rw [ih,digits_append pos lt]
  · rintro rfl; exact spells_digits _

/-- Exact significand text and decimal exponent specified by the
non-omitted precision clauses. Zero is a separate case in both methods. -/
def Significand (m : Magnitude) (f : Nat) (ds : Units) (e : Int) : Prop :=
  (m = 0 ∧ ds = List.replicate (f+1) 48 ∧ e = 0) ∨
  (m ≠ 0 ∧ ∃ c : Nat, SignificantChoice m f ⟨c,e⟩ ∧ Spells c ds)

theorem parts_iff (m : Magnitude) (f : Nat) (ds : Units) (e : Int) :
    Significand m f ds e ↔ (ds,e) = parts m f := by
  by_cases zero : m = 0
  · simp [Significand,parts,zero]
  · have eq : parts m f = (digits decimal (significant m f).coefficient,
        (significant m f).exponent) := by rw [parts,ite_eq_right zero]
    rw [eq]
    simp only [Significand,zero,false_and,false_or,
      significant_iff m zero,spells_iff]
    generalize significant m f = a
    cases a
    simp [and_assoc,and_comm,zero]

/-- An exact digit split with neither truncation nor extra padding. -/
def SplitPoint (ds : Units) (i j : Nat) (out : Units) : Prop :=
  ∃ front back : Units, front.length = i ∧ back.length = j ∧
    ds = front ++ back ∧ out = front ++ [46] ++ back

theorem split_iff (length : List.length ds = i+j) :
    SplitPoint ds i j out ↔ out = point ds i := by
  constructor
  · rintro ⟨left,right,rfl,_,rfl,rfl⟩
    simp [point]
  · rintro rfl
    exact ⟨ds.take i,ds.drop i,by simp; omega,by simp; omega,(List.take_append_drop _ _).symm,rfl⟩

/-- Literal zero-padding and decimal-point placement from toFixed. -/
def FixedLayout (m : Magnitude) (f : Nat) (out : Units) : Prop :=
  ∃ z : Int, FixedChoice m f z ∧ ∃ ds, Spells z.toNat ds ∧
    if f = 0 then out = ds
    else
      let padded := if ds.length ≤ f then List.replicate (f+1-ds.length) 48 ++ ds else ds
      0 < padded.length-f ∧ SplitPoint padded (padded.length-f) f out

theorem fixed_layout_iff (m : Magnitude) (f : Nat) (out : Units) :
    FixedLayout m f out ↔ out = fixedUnits m f := by
  simp only [FixedLayout,fixed_iff,exists_eq_left,Int.toNat_natCast,spells_iff,fixedUnits]
  generalize digits decimal (fixedInteger m f) = ds
  split
  · rfl
  next ne =>
    have eq : (if ds.length ≤ f then List.replicate (f+1-ds.length) 48 ++ ds else ds) =
        List.replicate (f+1-ds.length) 48 ++ ds := by
      split
      · rfl
      next gt => simp [show f+1-ds.length = 0 by omega]
    rw [eq]
    let padded := List.replicate (f+1-ds.length) (48:Unit16) ++ ds
    have pos : f < padded.length := by unfold padded; simp; omega
    exact (and_iff_right (show 0 < padded.length-f by omega)).trans
      (split_iff (by change padded.length = padded.length-f+f; omega))

end Ecma262.Runtime.NumberFormat
