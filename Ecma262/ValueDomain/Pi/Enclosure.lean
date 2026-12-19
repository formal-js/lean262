module

public import Ecma262.ValueDomain.Pi.Circle

@[expose] public section

namespace Ecma262.ValueDomain.Real.Circle
open scoped Algebra

/-- A certificate for the inequality L ≤ K · arc ≤ H, given that the
endpoint dot product times D is in [a,b]. Each step bisects the angle
and doubles K. The integer square roots merely propose new endpoints.
All conditions, including the final squared inequalities, are checked
without division or rounding. -/
def check (D L H : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, a, b, K => decide (0 < a ∧ L*L*D + 2*b*K*K ≤ 2*D*K*K ∧
      2*D*D*K*K ≤ H*H*a*a + 2*a*D*K*K)
  | n+1, a, b, K =>
    let l := Nat.sqrt ((D+a)*D/2)
    let u := Nat.sqrt ((D+b)*D/2) + 1
    decide (2*l*l ≤ (D+a)*D ∧ (D+b)*D ≤ 2*u*u) && check D L H n l u (2*K)

def Bounds (p q : Point) (L H K : Nat) : Prop :=
  (∃ s, Polygon p q s ∧ (L:Real) ≤ s*K) ∧ (∀ s, Polygon p q s → s*K ≤ (H:Real))

theorem cast_le {a b : Nat} (h : a ≤ b) : (a : Real) ≤ (b : Real) :=
  (ofInt_le _ _).mpr (Int.ofNat_le.mpr h)

theorem cast_pos {a : Nat} (h : 0 < a) : 0 < (a : Real) :=
  (ofInt_lt _ _).mpr (Int.ofNat_lt.mpr h)

theorem cast_nn (a : Nat) : 0 ≤ (a:Real) := cast_le (Nat.zero_le a)

theorem cast_mul (a b : Nat) : ((a*b:Nat):Real) = (a:Real) * b := by
  change ofInt ↑(a*b) = ofInt a * ofInt b
  rw [ofInt_product,Int.natCast_mul]

theorem cast_add (a b : Nat) : ((a+b:Nat):Real) = (a:Real) + b := by
  change ofInt ↑(a+b) = ofInt a + ofInt b
  rw [← ofInt_add,Int.natCast_add]

theorem cast_two : ((2:Nat):Real) = 2 := rfl

theorem enclose_half {D a b l u : Nat} {c t : Real} (pt : 0 ≤ t)
    (eq : 2*(t*t) = 1+c) (lower : (a:Real) ≤ c*D) (upper : c*D ≤ (b:Real))
    (lo : 2*l*l ≤ (D+a)*D) (hi : (D+b)*D ≤ 2*u*u) :
    (l:Real) ≤ t*D ∧ t*D ≤ (u:Real) := by
  have low := cast_le lo
  have high := cast_le hi
  simp only [cast_mul,cast_add,cast_two] at low high
  have e : 2*(t*D*(t*D)) = ((D:Real)+c*D)*D := by
    rw [show 2*(t*D*(t*D)) = 2*(t*t)*D*D by grind only,eq]
    grind only
  have l1 := mul_le_mul_nonneg ((add_le_add_left _ _ (D:Real)).mpr lower) (cast_nn D)
  have u1 := mul_le_mul_nonneg ((add_le_add_left _ _ (D:Real)).mpr upper) (cast_nn D)
  exact ⟨sq_le (mul_nonneg pt (cast_nn D)) (by grind only),sq_le (cast_nn u) (by grind only)⟩

theorem det_le_chord (p q : Point) : det p q ≤ chord p q := by
  apply sq_le (chord_nn ..)
  rw [chord_dot]
  have := sums p q
  have := nn_sq (1-dot p q)
  grind only

theorem leaf {D a b K L H : Nat} {p q : Point} (ord : Before p q)
    (pd : 0 < D) (lower : (a:Real) ≤ dot p q*D) (upper : dot p q*D ≤ (b:Real))
    (pa : 0 < a) (lo : L*L*D + 2*b*K*K ≤ 2*D*K*K)
    (hi : 2*D*D*K*K ≤ H*H*a*a + 2*a*D*K*K) : Bounds p q L H K := by
  have low := cast_le lo
  have high := cast_le hi
  simp only [cast_mul,cast_add,cast_two] at low high
  have kd := cast_nn K
  have dd := cast_nn D
  have sq : chord p q*K*(chord p q*K)*(D:Real) = 2*((D:Real)-dot p q*D)*K*K := by
    rw [show chord p q*K*(chord p q*K)*(D:Real) =
      chord p q * chord p q * K*K*D by grind only,chord_dot]
    grind only
  constructor
  · refine ⟨_,.single ord,sq_le (mul_nonneg (chord_nn p q) kd) ?_⟩
    rw [← mul_le_iff (cast_pos pd),sq]
    have := mul_le_mul_nonneg (mul_le_mul_nonneg upper kd) kd
    grind only
  intro s h
  have l := mul_le_mul_left_nonneg h.bounds.2.1 lower
  have u := mul_le_mul_nonneg (le_trans h.bounds.2.2 (det_le_chord p q)) dd
  rw [← mul_assoc] at l
  have cross := mul_le_mul_nonneg (le_trans l u) kd
  rw [← mul_le_iff (cast_pos pa)]
  apply sq_le (mul_nonneg (cast_nn H) (cast_nn a))
  rw [show s*(K:Real)*(a:Real) = s*a*K by grind only]
  have e := mul_nonneg (mul_nonneg h.bounds.2.1 (cast_nn a)) kd
  have f := mul_nonneg (mul_nonneg (chord_nn p q) dd) kd
  refine le_trans (le_trans (mul_le_mul_nonneg cross e) (mul_le_mul_left_nonneg f cross)) ?_
  have bound := mul_le_mul_nonneg (mul_le_mul_nonneg (mul_le_mul_nonneg lower dd) kd) kd
  have yy := congrArg (· * (D:Real)) sq
  grind only

theorem join {p m q : Point} {L H K : Nat} (pm : Before p m) (mq : Before m q)
    (l : Bounds p m L H (2*K)) (r : Bounds m q L H (2*K)) : Bounds p q L H K := by
  constructor
  · obtain ⟨s,h,e⟩ := l.1
    obtain ⟨t,g,f⟩ := r.1
    rw [cast_mul,cast_two] at e f
    exact ⟨_,h.append g,by grind only⟩
  intro s h
  obtain ⟨a,b,u,v,le⟩ := h.split pm mq
  have e := l.2 a u
  have f := r.2 b v
  rw [cast_mul,cast_two] at e f
  exact le_trans (mul_le_mul_nonneg le (cast_nn K)) (by grind only)

/-- Soundness for arbitrary precision, subdivision depth, integer
witnesses, and endpoints in the closed quadrant. -/
theorem check_sound {n D L H a b K : Nat} {p q : Point} (ord : Before p q)
    (pd : 0 < D) (lower : (a:Real) ≤ dot p q*D) (upper : dot p q*D ≤ (b:Real))
    (ok : check D L H n a b K) : Bounds p q L H K := by
  induction n generalizing a b K p q with
  | zero =>
    simp only [check,decide_eq_true_eq] at ok
    exact leaf ord pd lower upper ok.1 ok.2.1 ok.2.2
  | succ n ih =>
    simp only [check,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
    obtain ⟨m,pm,mq,same,half⟩ := bisect ord
    have bounds := enclose_half (dot_nn ..) half lower upper ok.1.1 ok.1.2
    refine join pm mq (ih pm bounds.1 bounds.2 ok.2) ?_
    rw [same] at bounds
    exact ih mq bounds.1 bounds.2 ok.2

/-- 2³¹ equal subarcs in the quadrant. No individual vertices are
enumerated. Soundness handles every finite polygon, independent of its
number of sides or its placement. -/
theorem quadrant_bounds :
    Bounds east north 3141592653589793237 3141592653589793240 (2*10^18) := by
  have z : dot east north = 0 := by simp [dot,east,north]
  have base : ((0:Nat):Real) = dot east north * (↑(10^46:Nat):Real) := by
    rw [z,zero_mul];rfl
  apply check_sound (n := 31) quarter (by decide) (.inr base) (.inr base.symm)
  decide +kernel

end Ecma262.ValueDomain.Real.Circle
