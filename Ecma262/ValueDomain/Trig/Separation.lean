module

public import Ecma262.ValueDomain.Trig.Direction

@[expose] public section

namespace Ecma262.ValueDomain.Real.Trig.Separation
open scoped Algebra
open Circle
set_option exponentiation.threshold 8000

/-- Kernel evaluation of the standard well-founded square root at
12,840 bits is expensive. Bounded Newton iteration proposes witnesses.
The following verifier requires both defining inequalities at every
step and produces a certificate for the existing geometric theorem. -/
def propose (n : Nat) : Nat → Nat → Nat
  | 0, g => g
  | j+1, g =>
    let m := (g+n/g)/2
    if m < g then propose n j m else g

def verified (D L H : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, a, b, K => check D L H 0 a b K
  | n+1, a, b, K =>
    let x := (D+a)*D/2
    let y := (D+b)*D/2
    let l := propose x 15 D
    let u := propose y 15 D
    decide (l*l ≤ x ∧ x < (l+1)*(l+1) ∧ u*u ≤ y ∧ y < (u+1)*(u+1)) &&
      verified D L H n l (u+1) (2*K)

theorem is_sqrt {n g : Nat} (a : g*g ≤ n) (b : n < (g+1)*(g+1)) : g = n.sqrt := by
  rcases Nat.lt_trichotomy g n.sqrt with h|e|h
  · exact False.elim (Nat.not_le_of_lt b (Nat.le_trans (Nat.mul_le_mul h h) (Nat.sqrt_le n)))
  · exact e
  exact False.elim (Nat.not_le_of_lt (Nat.lt_succ_sqrt n) (Nat.le_trans (Nat.mul_le_mul h h) a))

theorem to_check {D L H n a b K : Nat} (h : verified D L H n a b K) :
    check D L H n a b K := by
  induction n generalizing a b K with
  | zero => exact h
  | succ n ih =>
    simp only [verified,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    obtain ⟨⟨p,q,r,s⟩,ok⟩ := h
    rw [is_sqrt p q,is_sqrt r s] at ok
    simp only [check,Bool.and_eq_true_iff,decide_eq_true_eq]
    refine ⟨⟨?_,?_⟩,ih ok⟩
    · rw [Nat.mul_assoc]
      have := Nat.sqrt_le ((D+a)*D/2)
      omega
    rw [Nat.mul_assoc]
    have := Nat.lt_succ_sqrt ((D+b)*D/2)
    rw [Nat.succ_eq_add_one] at this
    omega

/-- 1590 bisections certify an enclosure with width 2⁻³¹⁶⁰. All
integer witnesses, including the continued-fraction pair below, enter
the proof only through independently verified inequalities.

To reproduce L, run the recurrence for b in Circle.check starting at
zero, with D = 2^6420. Then take the integer square root of the floor
of 2*(D−b)*K²/D with K = 2^(3160+1591). The fraction p/q is the first
continued-fraction convergent of L*Number.scale/d satisfying the two
integer inequalities in fractional_interval with M = B. -/
def L : Nat := 0x3243f6a8885a308d313198a2e03707344a4093822299f31d0082efa98ec4e6c89452821e638d01377be5466cf34e90c6cc0ac29b7c97c50dd3f84d5b5b54709179216d5d98979fb1bd1310ba698dfb5ac2ffd72dbd01adfb7b8e1afed6a267e96ba7c9045f12c7f9924a19947b3916cf70801f2e2858efc16636920d871574e69a458fea3f4933d7e0d95748f728eb658718bcd5882154aee7b54a41dc25a59b59c30d5392af26013c5d1b023286085f0ca417918b8db38ef8e79dcb0603a180e6c9e0e8bb01e8a3ed71577c1bd314b2778af2fda55605c60e65525f3aa55ab945748986263e8144055ca396a2aab10b6b4cc5c341141e8cea15486af7c72e993b3ee1411636fbc2a2ba9c55d741831f6ce5c3e169b87931eafd6ba336c24cf5c7a325381289586773b8f48986b4bb9afc4bfe81b6628219361d809ccfb21a991487cac605dec8032ef845d5de98575b1dc262302eb651b8823893e81d396acc50f6d6ff383f442392e0b4482a484200469c8f04a9e1f9b5e21c66842f6e96c9a670c9c61abd388f06a51a0
def q : Nat := 0xad5a7cb091a5c032a4c433fabe3a43114ec0c2b3fdd43bf35e3008c720d9fafc1aa38992d33e4afb3423ba961cc10739c637377f77c4defcad3a0e7232c0ede7ea6fcf2416e124b2c75bd6357aabdf13065b6b12c90d36e4f1573c12f6c9394df8dc2b43eebbaa55cacb260ea4ba4c8df0d690071fedfe980415cc812bcfb639
def p : Nat := 0x8826c840c8c48ab90f84be32cbce18e409321bd8ddf81d8cbc64cd93109553e4754411c8060849bc636deec8b2d8690f111ce0dc633d1410f0acedc4a7f75ba96ffac2a91498f2482ad78d807db5555bd1e533c8b9484a6aa80e7cc56c9a2ae7358e77b31b1932dca56b36c772cd3ab2f6d56e195f4badf653afc691f9be558c643240b161019d8ad4b8db696c3802eb57da8e380e587cd4aa6da5a3534c72cf12b59e55cd850d7f22e538c7031b79e226fa685f4306ce1eb50330fcb97d9cc39192cc7861d6b8bb9fbd864079eb857450d3776b1d4fbdf6e3a0e9656657748bfb4f9d457fb57f43a6ce6aee4396214c520f80bff5a94d6eeb2f1d65f4c0be99702ce99efad8f
def D : Nat := 2^3210 * 2^3210
def d : Nat := 2^3160
def B : Nat := 2^1025

set_option maxRecDepth 15000 in
set_option maxHeartbeats 8000000 in
theorem certificate : verified D L (L+1) 1590 0 0 (2*d) := by decide +kernel

theorem high_precision : (L:Real) ≤ pi*d ∧ pi*d ≤ ↑(L+1:Nat) := by
  have base : ((0:Nat):Real) = dot east north * D := by
    simp only [dot,east,north,zero_mul,mul_zero,add_zero];rfl
  have ⟨⟨s,p,low⟩,high⟩ := check_sound quarter (by decide +kernel)
    (.inr base) (.inr base.symm) (to_check certificate)
  let K := 2*d
  have eq : pi*d = quarterLength*(K:Real) := by
    unfold K pi
    rw [cast_mul,cast_two]
    grind only
  rw [eq]
  constructor
  · exact le_trans low (mul_le_mul_nonneg (quarter_upper p) (cast_nn K))
  have pos := cast_pos (show 0 < K by decide +kernel)
  have le : quarterLength ≤ divide ↑(L+1:Nat) K (ne_of_pos pos) := by
    apply quarter_least
    intro x h
    rw [← mul_le_iff pos,divide_mul]
    exact high x h
  have := mul_le_mul_nonneg le (.inl pos)
  rwa [divide_mul] at this

theorem cast_lt {a b : Nat} (h : a < b) : (a:Real) < (b:Real) :=
  (ofInt_lt _ _).mpr (Int.ofNat_lt.mpr h)

theorem fractional_interval {D N A P M : Nat} {x : Real} (pd : 0 < D)
    (lo : (N:Real) ≤ x*D) (hi : x*D ≤ ↑(N+1:Nat))
    (l : P*D < N*A) (h : (N+1)*A*M < P*M*D + D) :
    (P:Real) < x*A ∧ x*A*M < (P:Real)*M+1 := by
  have l1 := cast_lt l
  have h1 := cast_lt h
  simp only [cast_add,cast_mul] at l1 h1 hi
  have low := mul_le_mul_nonneg lo (cast_nn A)
  have high := mul_le_mul_nonneg (mul_le_mul_nonneg hi (cast_nn A)) (cast_nn M)
  constructor <;> rw [← mul_lt_iff (cast_pos pd)] <;> grind only

theorem gap :
    (p:Real) < pi*(↑(Number.scale*q:Nat):Real) ∧
      pi*(↑(Number.scale*q:Nat):Real)*B < (p:Real)*B+1 :=
  fractional_interval (D := d) (N := L) (by decide +kernel)
    high_precision.1 high_precision.2 (by decide +kernel) (by decide +kernel)

theorem no_integer {x : Real} {P M : Nat} (lo : (P:Real) < x)
    (hi : x*M < (P:Real)*M + 1) {k : Int} (pk : 0 < k) (small : k ≤ M) (z : Int) :
    ofInt k * x ≠ ofInt z := by
  intro e
  have kp : 0 < ofInt k := (ofInt_lt 0 _).mpr pk
  have kl : ofInt k ≤ (M:Real) := (ofInt_le ..).mpr small
  have l := mul_lt_mul_pos lo kp
  have d : 0 ≤ x-(P:Real) := by grind only
  have u := mul_le_mul_left_nonneg d kl
  have a : ofInt P * ofInt k < ofInt z := by
    rw [← e,mul_comm (ofInt k)]
    exact l
  have b : ofInt z < ofInt P * ofInt k + ofInt 1 := by
    change ofInt z < (P:Real)*ofInt k+1
    grind only
  rw [ofInt_product,ofInt_lt] at a
  rw [ofInt_product,← ofInt_add,ofInt_lt] at b
  omega

theorem one_le_pi : 1 ≤ pi := by
  have g := (angle_bounds quarter).1
  rw [angle_north,angle_east] at g
  have f : (1:Real) ≤ chord east north := by
    apply sq_le (chord_nn ..)
    rw [chord_dot]
    simp only [dot,east,north,mul_zero,zero_mul,add_zero]
    grind only
  rw [pi_eq]
  grind only

open Number (scale ticks signed)
open Number.Rounding

theorem bound (s : Bool) (m : Magnitude) : 2*finite s m < (B:Real) := by
  have g := grid_strict (j := m.val) (k := limit) m.isLt
  rw [grid_finite,grid_limit] at g
  have e : B*scale = 2*(2^1024*scale) := by decide +kernel
  have h : (2:Int)*signed s (ticks m) < ↑(B*scale:Nat) := by
    rw [e,Int.natCast_mul]
    cases s <;> simp only [signed,ite_false,ite_true,Bool.false_eq_true] <;> omega
  rw [← mul_lt_iff (cast_pos (show 0 < scale by decide)),mul_assoc,finite]
  change 2*(ofTicks (signed s (ticks m))*ofInt scale) < (B:Real) * (scale:Real)
  rw [ticks_scale,← cast_mul]
  change ofInt 2 * _ < ofInt _
  rw [ofInt_product,ofInt_lt]
  exact h

theorem excludes {x : Real} (hi : 2*x < (B:Real)) {z : Int} (ticks : x * ofInt scale = ofInt z)
    {k : Int} (pos : 0 < k) (pole : 2*x = ofInt k * pi) : False := by
  have kp : 0 < ofInt k := (ofInt_lt 0 _).mpr pos
  have h := mul_le_mul_left_nonneg (.inl kp) one_le_pi
  have small : k ≤ B := (ofInt_le ..).mp (by change ofInt k ≤ (B:Real);grind only)
  apply no_integer gap.1 gap.2 pos small (2*z*q)
  rw [cast_mul,← mul_assoc,← mul_assoc,← pole,mul_assoc (2:Real) x,mul_assoc (2:Real)]
  change 2*(x*ofInt scale*ofInt q) = _
  rw [ticks,ofInt_product]
  change ofInt 2*ofInt _ = _
  rw [ofInt_product,Int.mul_assoc]

/-- A binary64 argument cannot be a pole of the real tangent. The exact
half-turn multiplier is an integer of magnitude below 2¹⁰²⁵. Multiplying
the verified gap by this integer would put another integer strictly
between consecutive integers. -/
theorem finite_nonpole (s : Bool) (m : Magnitude) : cos (finite s m) ≠ 0 := by
  intro h
  obtain ⟨k,nz,e⟩ := pole h
  have eq : finite (!s) m = -finite s m := by
    apply cancel (ofInt_nonzero (a := scale) (by decide))
    rw [finite,finite,neg_mul,ticks_scale,ticks_scale,← ofInt_neg]
    cases s <;> simp [Number.numerator,signed]
  rcases Int.lt_or_gt_of_ne nz with neg|pos
  · apply excludes (bound (!s) m) (ticks_scale _) (k := -k) (by omega)
    rw [eq,mul_neg,ofInt_neg,neg_mul,e]
  exact excludes (bound s m) (ticks_scale _) pos e

end Ecma262.ValueDomain.Real.Trig.Separation
