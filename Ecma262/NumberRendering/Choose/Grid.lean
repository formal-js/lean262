module

public import Ecma262.NumberRendering.Choose.Interval

@[expose] public section

namespace Ecma262.Number.Rendering.Search
open Rounding
set_option exponentiation.threshold 2200

/-- A common radix denominator for every potentially shortest spelling.
The exponent bound n ≥ -1074 and precision bound k ≤ 55 give n-k ≥ -1129.
Storing the scaled target and denominator avoids reconstructing both on
every probe. -/
def bias : Nat := 1074+55

structure Frame (b : Radix) (m : Magnitude) where
  d : Nat
  q : Nat
  j : Nat
  denominator : d = b.val^bias
  target : q = ticks m * d
  enough : 55 ≤ j
  lower : b.val^j * scale ≤ q
  upper : q < b.val^(j+1) * scale

theorem start_lower (b : Radix) (m : Magnitude) (nz : m ≠ 0) :
    b.val^55 * scale ≤ ticks m * b.val^bias := by
  have pos := ticks_positive m nz
  have grow : scale ≤ b.val^1074 := Nat.pow_le_pow_left b.property.1 _
  rw [bias,Nat.pow_add,Nat.mul_comm (b.val^55)]
  have p := Nat.mul_le_mul_right (b.val^bias) (show 1 ≤ ticks m from pos)
  rw [Nat.one_mul,bias,Nat.pow_add] at p
  exact Nat.le_trans (Nat.mul_le_mul_right _ grow) p

theorem end_upper (b : Radix) (m : Magnitude) :
    ticks m * b.val^bias < b.val^(1024+bias) * scale := by
  have upper := grid_strict (show m.val < limit from m.isLt)
  rw [grid_finite,grid_limit] at upper
  rw [Nat.pow_add,Nat.mul_right_comm _ _ scale]
  have grow : 2^1024 ≤ b.val^1024 := Nat.pow_le_pow_left b.property.1 _
  exact Nat.mul_lt_mul_of_pos_right
    (Nat.lt_of_lt_of_le upper (Nat.mul_le_mul_right _ grow)) (power_positive b _)

/-- The first binary search locates the exponent of the leading digit. -/
def prepare (b : Radix) (m : Magnitude) (nz : m ≠ 0) : Frame b m :=
  let d := b.val^bias
  let q := ticks m * d
  let test := fun j : Nat => decide (q < b.val^j*scale)
  have first : test 55 = false := decide_eq_false (Nat.not_lt_of_le (start_lower b m nz))
  have last : test (1024+bias) = true := decide_eq_true (end_upper b m)
  have spec := boundary_spec test 55 (1024+bias) (by decide) first last
  ⟨d,q,boundary test 55 (1024+bias),rfl,rfl,spec.1,
    Nat.le_of_not_lt (of_decide_eq_false spec.2.2.1),of_decide_eq_true spec.2.2.2⟩

namespace Frame
variable {b : Radix} {m : Magnitude} (f : Frame b m)

theorem positive : 0 < f.d := by rw [f.denominator]; exact power_positive _ _

def unit (k : Nat) := b.val^(f.j+1-k)*scale

theorem unit_pos (k : Nat) : 0 < f.unit k :=
  Nat.mul_pos (power_positive b _) (by decide)

/-- The lower grid neighbor has exactly k digits. The upper neighbor may
carry into the next exponent band and then needs a single significant digit. -/
theorem floor_bounds {k : Nat} (pos : 1 ≤ k) (small : k ≤ 55) :
    b.val^(k-1) ≤ f.q / f.unit k ∧ f.q / f.unit k < b.val^k := by
  have large := f.enough
  constructor
  · rw [Nat.le_div_iff_mul_le (f.unit_pos k),unit,← Nat.mul_assoc,← Nat.pow_add,
      show k-1+(f.j+1-k) = f.j by omega]
    exact f.lower
  · rw [Nat.div_lt_iff_lt_mul (f.unit_pos k),unit,← Nat.mul_assoc,← Nat.pow_add,
      show k+(f.j+1-k) = f.j+1 by omega]
    exact f.upper

theorem scaled {w : Numeral} (rep : w.represents b m) (small : w.k ≤ 55) (nz : m ≠ 0) :
    let e := (w.n - w.k + bias).toNat
    Best (w.s * b.val^e * scale) f.d m.val := by
  intro e
  let x := w.n - w.k
  let factor := bias-(-x).toNat
  have lower := (rep.radix_range nz).1
  have a : e = x.toNat + factor := by unfold e factor x bias; omega
  have denom : (-x).toNat + factor = bias := by unfold factor x bias; omega
  rw [← recovers_iff f.positive,recovers_value]
  have value := rep.2.2.2
  have hd := power_positive b (-x).toNat
  rw [← roundTicks_scaled _ _ _ (b.val^factor) _ (power_positive b _)] at value
  refine Eq.trans (roundTicks_congr ?_ ?_) value
  · rw [a,Nat.pow_add]
    unfold x
    ac_rfl
  · rw [f.denominator,← Nat.pow_add,denom]

/-- Coarser precision uses a subset of grid points. If another spelling
uses a lower exponent band entirely, the lower neighbor is between that
spelling and the target. This avoids scanning possible decimal exponents. -/
theorem locate {w : Numeral} (rep : w.represents b m) {k : Nat}
    (few : w.k ≤ k) (small : k ≤ 55) (nz : m ≠ 0) :
    ∃ n, Best n f.d m.val ∧ (n ≤ f.q / f.unit k * f.unit k ∨ f.unit k ∣ n) := by
  let e := (w.n - w.k + bias).toNat
  have positive := rep.1
  have large := f.enough
  refine ⟨w.s*b.val^e*scale,f.scaled rep (Nat.le_trans few small) nz,?_⟩
  by_cases same : f.j+1-k ≤ e
  · right
    have div := Nat.pow_dvd_pow b.val same
    exact Nat.mul_dvd_mul_right (Nat.dvd_mul_left_of_dvd div w.s) scale
  · left
    have edge := Nat.mul_le_mul_right (f.unit k) (f.floor_bounds (by omega) small).1
    rw [unit,← Nat.mul_assoc,← Nat.pow_add,
      show k-1+(f.j+1-k) = f.j by omega] at edge
    apply Nat.le_trans _ edge
    apply Nat.mul_le_mul_right
    have bound := Nat.mul_le_mul_right (b.val^e) (Nat.le_of_lt rep.2.2.1)
    rw [← Nat.pow_add] at bound
    exact Nat.le_trans bound (Nat.pow_le_pow_right
      (show 0 < b.val by have := b.property; omega) (by omega))

theorem neighbors {w : Numeral} (rep : w.represents b m) {k : Nat}
    (few : w.k ≤ k) (small : k ≤ 55) (nz : m ≠ 0) :
    Best (f.q / f.unit k * f.unit k) f.d m.val ∨
    Best ((f.q / f.unit k + 1) * f.unit k) f.d m.val := by
  obtain ⟨n,best,position⟩ := f.locate rep few small nz
  have lo := Nat.div_mul_le_self f.q (f.unit k)
  have hi := Nat.lt_mul_div_succ f.q (f.unit_pos k)
  rw [Nat.mul_comm] at hi
  by_cases low : n ≤ f.q / f.unit k * f.unit k
  · exact .inl (between best (.inl ⟨low,by rwa [← f.target]⟩))
  · obtain ⟨s,rfl⟩ := position.resolve_left low
    have greater : f.q / f.unit k < s := by
      rw [Nat.mul_comm] at low
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_not_le low)
    exact .inr (between best (.inr ⟨by rw [← f.target]; exact Nat.le_of_lt hi,
      by rw [Nat.mul_comm _ s]; exact Nat.mul_le_mul_right _ greater⟩))

def coefficient (k : Nat) := pick m f.q (f.unit k) f.d f.positive

def works (k : Nat) : Bool :=
  if k = 0 then false else
    let a := f.unit k
    let s := pick m f.q a f.d f.positive
    recovers m (s*a) f.d f.positive

theorem complete {w : Numeral} (rep : w.represents b m) {k : Nat}
    (few : w.k ≤ k) (small : k ≤ 55) (nz : m ≠ 0) : f.works k = true := by
  have pos := rep.1
  rw [works,ite_eq_right (by omega)]
  exact pick_hit f.positive (f.neighbors rep few small nz)

def normalized (b : Radix) (s k e t : Nat) : Numeral :=
  if s = b.val^k then ⟨((k+e : Nat) : Int) - t + 1,1,1⟩
  else ⟨(e:Int) - t + k,k,s⟩

theorem normalized_spec {s k e t : Nat} (pos : 1 ≤ k) (lo : b.val^(k-1) ≤ s)
    (hi : s ≤ b.val^k)
    (value : roundTicks false (s*b.val^e*scale) (b.val^t) (power_positive b _) = .finite false m) :
    (normalized b s k e t).represents b m ∧ (normalized b s k e t).k ≤ k := by
  unfold normalized
  split
  next carry =>
    rw [carry,← Nat.pow_add] at value
    have two : 1 < b.val^1 := by rw [Nat.pow_one]; exact b.property.1
    exact ⟨scaled_representation b m 1 1 (k+e) t
      (by decide) (by simp) two (by rwa [Nat.one_mul]),pos⟩
  next below =>
    exact ⟨scaled_representation b m s k e t pos lo (by omega) value,Nat.le_refl _⟩

def candidate (k : Nat) : Numeral :=
  normalized b (f.coefficient k) k (f.j+1-k) bias

theorem works_value {k : Nat} (ok : f.works k = true) (pos : 1 ≤ k) :
    roundTicks false (f.coefficient k * b.val^(f.j+1-k) * scale)
      (b.val^bias) (power_positive b _) = .finite false m := by
  rw [works,ite_eq_right (show k ≠ 0 by omega)] at ok
  refine Eq.trans (roundTicks_congr ?_ f.denominator.symm) ((recovers_value _).mp ok)
  exact Nat.mul_assoc _ _ _

theorem sound {k : Nat} (ok : f.works k = true) (small : k ≤ 55) :
    (f.candidate k).represents b m ∧ (f.candidate k).k ≤ k := by
  have pos : 1 ≤ k := by
    cases k with
    | zero => contradiction
    | succ => omega
  have value := f.works_value ok pos
  obtain ⟨lo,hi⟩ := f.floor_bounds pos small
  have adj : f.coefficient k = f.q / f.unit k ∨ f.coefficient k = f.q / f.unit k + 1 :=
    pick_neighbor _ _ _ _ _
  exact normalized_spec pos (by omega) (by omega) value

end Frame
end Ecma262.Number.Rendering.Search
