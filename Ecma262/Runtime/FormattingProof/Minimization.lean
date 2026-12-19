module

public import Ecma262.Runtime.NumberFormatting
public import Ecma262.NumberRendering

@[expose] public section

namespace Ecma262.Runtime.NumberFormat
set_option exponentiation.threshold 4096

/-- Compare distances over a common positive denominator. The tie-break
favors the larger of the two candidates. -/
def distance (n q : Nat) := (n - q) + (q - n)
def preferred (n chosen other : Nat) : Prop :=
  distance n chosen ≤ distance n other ∧
  (distance n chosen = distance n other → other ≤ chosen)

/-- No candidate outside the open interval between the two grid points
bracketing n can improve on nearest. b clears a further denominator in
the competing decimal representation. -/
theorem nearest_preferred (n d b other : Nat) (hd : 0 < d) (hb : 0 < b)
    (gap : other ≤ n / d * d * b ∨ (n / d + 1) * d * b ≤ other) :
    preferred (n*b) (nearest n d * d * b) other := by
  have eq := Nat.div_add_mod n d
  rw [Nat.mul_comm d] at eq
  have eq' := congrArg (· * b) eq
  rw [Nat.add_mul] at eq'
  have rem := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt n hd) hb
  simp only [preferred,distance,nearest]
  rw [Nat.add_mul, Nat.one_mul,Nat.add_mul] at gap
  split
  next h =>
    have half := Nat.mul_le_mul_right b h
    rw [Nat.mul_assoc] at half
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul]
    omega
  next h =>
    have half := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge h) hb
    rw [Nat.mul_assoc] at half
    rw [Nat.add_zero]
    omega

theorem fixed_nearest (m : Magnitude) (f other : Nat) :
    preferred (Number.ticks m * 10^f) (fixedInteger m f * Number.scale)
      (other * Number.scale) := by
  let n := Number.ticks m * 10^f
  have hd : 0 < Number.scale := by decide
  have gap : other * Number.scale ≤ n / Number.scale * Number.scale ∨
      (n / Number.scale + 1) * Number.scale ≤ other * Number.scale := by
    by_cases h : other ≤ n / Number.scale
    · exact .inl (Nat.mul_le_mul_right _ h)
    · exact .inr (Nat.mul_le_mul_right _ (by omega))
  simpa [fixedInteger,n] using
    nearest_preferred n Number.scale 1 (other * Number.scale) hd (by decide) (by simpa using gap)

theorem quotient_bounds (n d f : Nat) (lower : 10^d ≤ n) (upper : n < 10^(d+1)) :
    10^f ≤ n * 10^f / 10^d ∧ n * 10^f / 10^d < 10^(f+1) := by
  have pos : 0 < 10^d := Nat.pow_pos (by decide)
  constructor
  · rw [Nat.le_div_iff_mul_le pos, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ lower
  · rw [Nat.div_lt_iff_lt_mul pos]
    have bound := Nat.mul_lt_mul_of_pos_right upper (Nat.pow_pos (show 0 < 10 by decide) (n := f))
    rw [← Nat.pow_add, show d + 1 + f = f + 1 + d by omega, Nat.pow_add] at bound
    exact bound

theorem decimal_gap (q d f s i j : Nat) (qlo : 10^f ≤ q) (qhi : q < 10^(f+1))
    (slo : 10^f ≤ s) (shi : s < 10^(f+1)) :
    s * 10^i ≤ q * 10^d * 10^j ∨ (q+1) * 10^d * 10^j ≤ s * 10^i := by
  simp only [Nat.mul_assoc, ← Nat.pow_add]
  by_cases eq : i = d+j
  · subst i
    by_cases h : s ≤ q
    · exact .inl (Nat.mul_le_mul_right _ h)
    · exact .inr (Nat.mul_le_mul_right _ (by omega))
  by_cases lt : i < d+j
  · left
    calc
      _ ≤ 10^(f+1) * 10^i := Nat.mul_le_mul_right _ (Nat.le_of_lt shi)
      _ = 10^f * 10^(i+1) := by rw [← Nat.pow_add, ← Nat.pow_add, show f+1+i = f+(i+1) by omega]
      _ ≤ q * 10^(d+j) := Nat.mul_le_mul qlo (Nat.pow_le_pow_right (by decide) lt)
  · right
    calc
      _ ≤ 10^(f+1) * 10^(d+j) := Nat.mul_le_mul_right _ qhi
      _ = 10^f * 10^(d+j+1) := by rw [← Nat.pow_add, ← Nat.pow_add, show f+1+(d+j) = f+(d+j+1) by omega]
      _ ≤ s * 10^i := Nat.mul_le_mul slo (Nat.pow_le_pow_right (by decide) (by omega))

def gridValue (a : Decimal) := a.coefficient * 10^(a.exponent + 1074).toNat

theorem nearest_bounded (n d f : Nat) (lower : 10^f ≤ n/d) (upper : n/d < 10^(f+1)) :
    10^f ≤ nearest n d ∧ nearest n d ≤ 10^(f+1) := by
  unfold nearest
  split <;> omega

theorem normalize (q d f : Nat) (hq : 10^f ≤ q ∧ q ≤ 10^(f+1)) :
    let a := if q = 10^(f+1) then Decimal.mk (10^f) ((d : Int) + 1 - 1074)
      else Decimal.mk q ((d : Int) - 1074)
    10^f ≤ a.coefficient ∧ a.coefficient < 10^(f+1) ∧ -1074 ≤ a.exponent ∧
      gridValue a = q * 10^d := by
  simp only [gridValue]
  split
  next carry =>
    have pos : 0 < 10^f := Nat.pow_pos (by decide)
    simp only [Int.sub_add_cancel]
    refine ⟨Nat.le_refl _, ?_, by omega, ?_⟩
    · rw [Nat.pow_succ]; omega
    · rw [carry]
      change 10^f * 10^(d+1) = 10^(f+1) * 10^d
      rw [← Nat.pow_add, ← Nat.pow_add, show f+(d+1) = f+1+d by omega]
  next small =>
    simp only [Int.sub_add_cancel,Int.toNat_natCast]
    exact ⟨hq.1, Nat.lt_of_le_of_ne hq.2 small,by omega,True.intro⟩

theorem significant_normalized (m : Magnitude) (positive : m ≠ 0) (f : Nat) :
    let a := significant m f
    let d := decade (scaled m) 0 11
    10^f ≤ a.coefficient ∧ a.coefficient < 10^(f+1) ∧ -1074 ≤ a.exponent ∧
      gridValue a = nearest (scaled m * 10^f) (10^d) * 10^d := by
  obtain ⟨lo,hi⟩ := scaled_bounds m positive
  have bounds := decade_bounds (scaled m) 0 11 lo (by simpa using hi)
  obtain ⟨lower,upper⟩ := quotient_bounds _ _ f bounds.1 bounds.2
  exact normalize _ _ _ (nearest_bounded _ _ _ lower upper)

/-- Compare with every possible significand and integer exponent, including
candidates on finer or coarser decimal grids. The common scale is 10 raised to
1074 + f + j, where j clears any further negative powers. -/
theorem significant_nearest (m : Magnitude) (positive : m ≠ 0) (f s : Nat) (e : Int)
    (slo : 10^f ≤ s) (shi : s < 10^(f+1)) :
    let i := (e+1074).toNat
    let j := (-(e+1074)).toNat
    preferred (scaled m * 10^f * 10^j) (gridValue (significant m f) * 10^j) (s * 10^i) := by
  intro i j
  obtain ⟨lo,hi⟩ := scaled_bounds m positive
  have bounds := decade_bounds (scaled m) 0 11 lo (by simpa using hi)
  obtain ⟨lower,upper⟩ := quotient_bounds _ _ f bounds.1 bounds.2
  rw [(significant_normalized m positive f).2.2.2]
  exact nearest_preferred _ _ _ _ (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    (decimal_gap _ _ _ _ i j lower upper slo shi)

/-- Formula in the omitted fractional digit case, expressed using the draft's
exponent e and number f of digits after the decimal point. -/
def roundTrips (m : Magnitude) (s f : Nat) (e : Int) : Prop :=
  10^f ≤ s ∧ s < 10^(f+1) ∧
    Number.roundTicks false (s * 10^(e-f).toNat * Number.scale)
      (10^(-(e-f)).toNat) (Nat.pow_pos (by decide)) = .finite false m

theorem roundTrips_iff (m : Magnitude) (s f : Nat) (e : Int) :
    roundTrips m s f e ↔ (Number.Numeral.mk (e+1) (f+1) s).represents decimal m := by
  simp [Number.Numeral.represents,decimal,roundTrips,show e + 1 - ((f : Int) + 1) = e - f by omega]

theorem from_numeral {m : Magnitude} {w : Number.Numeral} (rep : w.represents decimal m) :
    roundTrips m w.s (w.k-1) (w.n-1) := by
  have hk : 1 ≤ w.k := rep.1
  rw [roundTrips_iff,Int.sub_add_cancel,Nat.sub_add_cancel hk]
  exact rep

theorem shortest_iff (m : Magnitude) (s f : Nat) (e : Int) :
    let w := Number.Numeral.mk (e+1) (f+1) s
    (roundTrips m s f e ∧ ∀ s' f' e', roundTrips m s' f' e' → f ≤ f') ↔
      w.represents decimal m ∧ ∀ y : Number.Numeral, y.represents decimal m → w.k ≤ y.k := by
  intro w
  constructor
  · rintro ⟨rep,mini⟩
    refine ⟨(roundTrips_iff _ _ _ _).mp rep, ?_⟩
    intro y ok
    have hk : 1 ≤ y.k := ok.1
    have := mini _ _ _ (from_numeral ok)
    change f+1 ≤ y.k
    omega
  · rintro ⟨rep,mini⟩
    refine ⟨(roundTrips_iff _ _ _ _).mpr rep, ?_⟩
    intro s' f' e' ok
    have h : f+1 ≤ f'+1 := mini _ ((roundTrips_iff _ _ _ _).mp ok)
    omega

/-- Every permitted shortest choice has a corresponding runtime derivation. -/
theorem shortest_runs (δ : Dispatch) (h : Heap) (m : Magnitude) (s f : Nat) (e : Int)
    (ok : roundTrips m s f e) (mini : ∀ s' f' e', roundTrips m s' f' e' → f ≤ f') :
    Runs δ h (shortestExponential m) h (.ok (scientific (digits decimal s) f e)) := by
  obtain ⟨rep,small⟩ := (shortest_iff m s f e).mp ⟨ok,mini⟩
  refine .step (.shortestDecimal rep small) ?_
  simp only [Program.bind, Int.add_sub_cancel,Nat.add_sub_cancel]
  exact .done

end Ecma262.Runtime.NumberFormat
