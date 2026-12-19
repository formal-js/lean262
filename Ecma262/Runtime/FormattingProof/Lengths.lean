module

public import Ecma262.Runtime.FormattingProof.Rollover

@[expose] public section

namespace Ecma262.Runtime.NumberFormat
open Number.Rendering
set_option exponentiation.threshold 4096

theorem sign_length (neg : Bool) (m : Magnitude) : (sign neg m).length ≤ 1 := by
  unfold sign
  split <;> simp

theorem point_length (ds : Units) (before : Nat) : (point ds before).length = ds.length + 1 := by
  simp [point]
  omega

theorem fixed_gap (m : Magnitude) (small : Number.ticks m < 10^21 * Number.scale) :
    Number.ticks m + Number.scale ≤ 10^21 * Number.scale := by
  by_cases low : m.val < 1075 * 2^52
  · have h := Number.Rounding.grid_strict low
    rw [Number.Rounding.grid_finite] at h
    exact Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt h) _) (by decide)
  · have whole : Number.scale ∣ Number.ticks m := by
      unfold Number.ticks
      dsimp only
      split
      · omega
      · exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _
    obtain ⟨n,eq⟩ := whole
    rw [eq,Nat.mul_comm] at small
    have bound := Nat.lt_of_mul_lt_mul_right small
    rw [eq,Nat.mul_comm,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ bound

theorem nearest_strict {n d top : Nat} (hd : 0 < d) (far : n+d ≤ top*d) :
    nearest n d < top := by
  have below : n < top*d := by omega
  have ne : nearest n d ≠ top := fun h => by
    have := (nearest_carry_iff hd below).mp h
    omega
  have le := (Nat.div_lt_iff_lt_mul hd).mpr below
  apply Nat.lt_of_le_of_ne _ ne
  unfold nearest
  split <;> omega

theorem fixed_integer_bound (m : Magnitude) (f : Nat)
    (small : Number.ticks m < 10^21 * Number.scale) : fixedInteger m f < 10^(21+f) := by
  apply nearest_strict (by decide)
  have p : 1 ≤ 10^f := Nat.pow_pos (by decide)
  have g := Nat.mul_le_mul_right (10^f) (fixed_gap m small)
  rw [Nat.add_mul,Nat.mul_right_comm (10^21)] at g
  rw [Nat.pow_add]
  exact Nat.le_trans (Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left Number.scale p) _) g

theorem fixed_length (m : Magnitude) (f : Nat)
    (small : Number.ticks m < 10^21 * Number.scale) :
    (fixedUnits m f).length ≤ 22+f := by
  have h := digits_length_le decimal _ (21+f) (by omega) (fixed_integer_bound m f small)
  unfold fixedUnits
  dsimp only
  split
  · omega
  · rw [point_length,List.length_append,List.length_replicate]
    omega

theorem fixed_bounded (neg : Bool) (m : Magnitude) (f : Nat) (ok : f ≤ 100)
    (small : Number.ticks m < 10^21 * Number.scale) :
    (sign neg m ++ fixedUnits m f).length ≤ 123 := by
  rw [List.length_append]
  have := sign_length neg m
  have := fixed_length m f small
  omega

theorem Decimal.Valid.length {a : Decimal} (ok : a.Valid f) :
    (digits decimal a.coefficient).length = f+1 :=
  digits_length_eq decimal a.coefficient (f+1) (Nat.succ_pos _) ok.1 ok.2

def PartsInRange (f : Nat) (x : Units × Int) :=
  x.1.length = f+1 ∧ -324 ≤ x.2 ∧ x.2 ≤ 308

theorem bounds_pair (ds : Units) (e : Int) (f : Nat)
    (len : ds.length = f+1) (bounds : -324 ≤ e ∧ e ≤ 308) :
    PartsInRange f (ds,e) := ⟨len,bounds⟩

theorem parts_bounds (m : Magnitude) (f : Nat) :
    (parts m f).1.length = f+1 ∧ -324 ≤ (parts m f).2 ∧ (parts m f).2 ≤ 308 := by
  change PartsInRange f (parts m f)
  by_cases zero : m = 0
  · simp [PartsInRange,parts,zero]
  · have eq : parts m f = (digits decimal (significant m f).coefficient,
        (significant m f).exponent) := by rw [parts,ite_eq_right zero]
    rw [eq]
    exact bounds_pair _ _ _ (significant_choice m zero f).1.length (significant_exponent m zero f)

theorem scientific_length (ds : Units) (e : Int) (f : Nat) (ok : e.natAbs < 1000) :
    (scientific ds f e).length ≤ ds.length + 6 := by
  have bound := digits_length_le decimal e.natAbs 3 (by decide) ok
  unfold scientific
  simp only [List.length_append,List.length_cons,List.length_nil]
  split
  · omega
  · rw [point_length]; omega

theorem exponential_bounded (neg : Bool) (m : Magnitude) (f : Nat) (ok : f ≤ 100) :
    (sign neg m ++ exponentialUnits m f).length ≤ 108 := by
  rw [List.length_append]
  have s := sign_length neg m
  obtain ⟨len,lo,hi⟩ := parts_bounds m f
  have t := scientific_length (parts m f).1 (parts m f).2 f (by omega)
  change (sign neg m).length + (scientific (parts m f).1 f (parts m f).2).length ≤ 108
  omega

theorem precision_bounded (neg : Bool) (m : Magnitude) (p : Nat) (lower : 1 ≤ p) (ok : p ≤ 100) :
    (sign neg m ++ precisionUnits m p).length ≤ 108 := by
  rw [List.length_append]
  have s := sign_length neg m
  obtain ⟨len,lo,hi⟩ := parts_bounds m (p-1)
  unfold precisionUnits
  generalize parts m (p-1) = pair at *
  obtain ⟨ds,e⟩ := pair
  dsimp only at *
  split
  · have t := scientific_length ds e (p-1) (by omega)
    omega
  · split
    · omega
    · split
      · rw [point_length]; omega
      · simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate]
        omega

theorem shortest_bounded {w : Number.Numeral} (neg : Bool) (m : Magnitude) (nz : m ≠ 0)
    (ok : w.Shortest decimal m) :
    (sign neg m ++ scientific (digits decimal w.s) (w.k-1) (w.n-1)).length ≤ 24 := by
  have s := sign_length neg m
  have coeff := ok.decimal_bound nz
  have exp := ok.1.decimal_range nz
  have t := scientific_length (digits decimal w.s) (w.n-1) (w.k-1) (by omega)
  rw [ok.1.length] at t
  rw [List.length_append]
  omega

theorem fallback_bounded (neg : Bool) (m : Magnitude) (h : Number.ToString (.finite false m) decimal out) :
    (sign neg m ++ out.val).length ≤ 26 := by
  have s := sign_length neg m
  have n := h.decimal_length_le
  rw [List.length_append]
  omega

end Ecma262.Runtime.NumberFormat
