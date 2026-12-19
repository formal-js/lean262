module

public import Ecma262.ValueDomain.Dyadic

@[expose] public section

namespace Ecma262.ValueDomain.Real
set_option exponentiation.threshold 2200

theorem add_regular (x y : Real) : Regular (fun i => x.digits i + y.digits i) 2 := by
  refine ⟨by decide,fun n => ?_⟩
  have := digit_bounds x n
  have := digit_bounds y n
  omega

theorem neg_regular (x : Real) : Regular (fun i => -x.digits i) 1 := by
  refine ⟨by decide,fun n => ?_⟩
  have := digit_bounds x n
  omega

theorem smul_regular (z : Int) (x : Real) :
    Regular (fun i => z * x.digits i) z.natAbs := by
  refine ⟨by omega,fun n => ?_⟩
  have := digit_bounds x n
  have bit : x.digits (n+1) = 2*x.digits n ∨ x.digits (n+1) = 2*x.digits n + 1 := by omega
  rcases bit with p|p
  · rw [p,← Int.mul_assoc z 2, Int.mul_comm z 2,Int.mul_assoc]; omega
  rw [p,Int.mul_add,Int.mul_one,← Int.mul_assoc z 2, Int.mul_comm z 2,Int.mul_assoc]
  omega

instance : OfNat Real 0 where ofNat := ofInt 0
noncomputable instance : Add Real where add x y := (add_regular x y).realize
noncomputable instance : Neg Real where neg x := (neg_regular x).realize
noncomputable instance : Sub Real where sub x y := x + -y

noncomputable def multiple (z : Int) (x : Real) := (smul_regular z x).realize
noncomputable def abs (x : Real) := if x.halves < 0 then -x else x

theorem digits_add (x y : Real) (i : Nat) :
    x.digits i + y.digits i - 2 ≤ (x+y).digits i ∧
    (x+y).digits i ≤ x.digits i + y.digits i + 2 :=
  (add_regular x y).bounds i

theorem digits_neg (x : Real) (i : Nat) :
    -x.digits i - 1 ≤ (-x).digits i ∧ (-x).digits i ≤ -x.digits i + 1 :=
  (neg_regular x).bounds i

theorem digits_multiple (z : Int) (x : Real) (i : Nat) :
    z * x.digits i - z.natAbs ≤ (multiple z x).digits i ∧
    (multiple z x).digits i ≤ z * x.digits i + z.natAbs :=
  (smul_regular z x).bounds i

theorem digits_zero (n : Nat) : (0 : Real).digits n = 0 := by
  change (ofInt 0).digits n = _
  simp [digits_ofInt]

theorem add_comm (x y : Real) : x+y = y+x := by
  apply digits_ext 4
  intro n
  have := digits_add x y n; have := digits_add y x n; omega

theorem add_assoc (x y z : Real) : x+y+z = x+(y+z) := by
  apply digits_ext 8
  intro n
  have := digits_add x y n; have := digits_add y z n
  have := digits_add (x+y) z n; have := digits_add x (y+z) n; omega

@[simp] theorem add_zero (x : Real) : x+0 = x := by
  apply digits_ext 2
  intro n
  have := digits_add x 0 n; rw [digits_zero] at this; omega

@[simp] theorem zero_add (x : Real) : 0+x = x := (add_comm ..).trans (add_zero x)

@[simp] theorem add_neg (x : Real) : x + -x = 0 := by
  apply digits_ext 3
  intro n
  have := digits_add x (-x) n; have := digits_neg x n
  rw [digits_zero]; omega

@[simp] theorem neg_add (x : Real) : -x + x = 0 := (add_comm ..).trans (add_neg x)

@[simp] theorem neg_neg (x : Real) : - -x = x := by
  calc - -x = - -x + (-x+x) := by rw [neg_add,add_zero]
       _ = x := by rw [← add_assoc,neg_add,zero_add]

@[simp] theorem neg_zero : -(0 : Real) = 0 := by simpa using neg_add 0

@[simp] theorem sub_self (x : Real) : x-x = 0 := add_neg x
@[simp] theorem sub_add_cancel (x y : Real) : x-y+y = x := by
  change x + -y + y = x
  rw [add_assoc,neg_add,add_zero]

theorem sub_eq_add_neg (x y : Real) : x-y = x + -y := rfl

theorem add_le_add {x y z t : Real} (a : x ≤ y) (b : z ≤ t) : x+z ≤ y+t := by
  apply le_of_digits 4
  intro n
  have := digits_add x z n; have := digits_add y t n
  have := digits_mono a n; have := digits_mono b n; omega

theorem add_le_add_iff (x y z : Real) : x+z ≤ y+z ↔ x ≤ y := by
  constructor
  · intro h
    have g := add_le_add h (le_refl (-z))
    simpa only [add_assoc,add_neg,add_zero] using g
  exact fun h => add_le_add h (le_refl _)

theorem add_lt_add_iff (x y z : Real) : x+z < y+z ↔ x < y := by
  rw [lt_iff_not_le,add_le_add_iff,← lt_iff_not_le]

theorem sub_lt_iff (x y z : Real) : x-y < z ↔ x < z+y := by
  rw [← add_lt_add_iff _ _ y,sub_add_cancel]

theorem sub_le_iff (x y z : Real) : x-y ≤ z ↔ x ≤ z+y := by
  rw [← add_le_add_iff _ _ y,sub_add_cancel]

theorem le_sub_iff (x y z : Real) : x ≤ y-z ↔ x+z ≤ y := by
  rw [← add_le_add_iff x _ z,sub_add_cancel]

theorem lt_sub_iff (x y z : Real) : x < y-z ↔ x+z < y := by
  rw [← add_lt_add_iff x _ z,sub_add_cancel]

theorem neg_le (x y : Real) : -x ≤ -y ↔ y ≤ x := by
  rw [← add_le_add_iff _ _ x,neg_add,← add_le_add_iff _ _ y,zero_add,add_comm (-y),
    add_assoc,neg_add,add_zero]

theorem neg_lt (x y : Real) : -x < -y ↔ y < x := by
  rw [lt_iff_not_le,neg_le,← lt_iff_not_le]

theorem abs_negative {x : Real} (h : x < 0) : abs x = -x := by
  have e : x.halves < 0 := (lt_boundary _ 0).mp h
  simp [abs,e]

theorem abs_nonnegative {x : Real} (h : 0 ≤ x) : abs x = x := by
  have e : 0 ≤ x.halves := (boundary_le 0 _).mp h
  simp [abs,Int.not_lt_of_ge e]


theorem ofInt_add (z t : Int) : ofInt (z+t) = ofInt z + ofInt t := by
  apply digits_ext 2
  intro n
  have h := digits_add (ofInt z) (ofInt t) n
  simp only [digits_ofInt,Int.add_mul] at *
  omega

theorem ofInt_neg (z : Int) : ofInt (-z) = -ofInt z := by
  apply digits_ext 1
  intro n
  have h := digits_neg (ofInt z) n
  simp only [digits_ofInt,Int.neg_mul] at *
  omega

theorem ofInt_le (z t : Int) : ofInt z ≤ ofInt t ↔ z ≤ t := by
  rw [← floor_spec,floor_ofInt]

theorem ofInt_lt (z t : Int) : ofInt z < ofInt t ↔ z < t := by
  rw [lt_iff_not_le,ofInt_le]; omega

theorem multiple_ofInt (q z : Int) : multiple q (ofInt z) = ofInt (q*z) := by
  apply digits_ext q.natAbs
  intro n
  have h := digits_multiple q (ofInt z) n
  simp only [digits_ofInt,Int.mul_assoc] at *
  omega

theorem multiple_add (p q : Int) (y : Real) :
    multiple (p+q) y = multiple p y + multiple q y := by
  apply digits_ext ((p+q).natAbs + (p.natAbs:Int) + q.natAbs + 2)
  intro n
  have h := digits_multiple (p+q) y n
  rw [Int.add_mul] at h
  have := digits_multiple p y n
  have := digits_multiple q y n
  have := digits_add (multiple p y) (multiple q y) n
  omega

@[simp] theorem multiple_zero (y : Real) : multiple 0 y = 0 := by
  apply digits_ext 0
  intro n
  have h := digits_multiple 0 y n
  simp [digits_zero] at *
  omega

@[simp] theorem multiple_one (y : Real) : multiple 1 y = y := by
  apply digits_ext 1
  intro n
  have h := digits_multiple 1 y n
  simp only [Int.one_mul] at h
  omega

theorem multiple_neg (p : Int) (y : Real) : multiple (-p) y = -multiple p y := by
  calc
    _ = multiple (-p) y + (multiple p y + -multiple p y) := by simp
    _ = _ := by rw [← add_assoc,← multiple_add,Int.add_left_neg,multiple_zero,zero_add]

theorem neg_multiple (p : Int) (y : Real) : multiple p (-y) = multiple (-p) y := by
  apply digits_ext ((3:Int) * p.natAbs)
  intro n
  have left := digits_multiple p (-y) n
  have right := digits_multiple (-p) y n
  rw [Int.neg_mul,Int.natAbs_neg] at right
  have bound := digits_neg y n
  have bit : (-y).digits n = -y.digits n - 1 ∨ (-y).digits n = -y.digits n ∨
      (-y).digits n = -y.digits n+1 := by omega
  rcases bit with h|h|h <;> rw [h] at left <;>
    simp only [Int.mul_sub,Int.mul_add,Int.mul_neg,Int.mul_one] at left <;> omega

theorem multiple_le {y : Real} (pos : 0 ≤ y) {p q : Int} (h : p ≤ q) :
    multiple p y ≤ multiple q y := by
  apply le_of_digits ((p.natAbs:Int) + q.natAbs)
  intro n
  have nonneg := digits_mono pos n
  rw [digits_zero] at nonneg
  have := digits_multiple p y n
  have := digits_multiple q y n
  have := Int.mul_le_mul_of_nonneg_right h nonneg
  omega

theorem multiple_lt {y : Real} (pos : 0 < y) {p q : Int} (h : p < q) :
    multiple p y < multiple q y := by
  have low := multiple_le (.inl pos) (show p+1 ≤ q by omega)
  rw [multiple_add,multiple_one] at low
  have lt : multiple p y < multiple p y + y := by
    rw [add_comm]
    simpa only [zero_add] using (add_lt_add_iff 0 y (multiple p y)).mpr pos
  rcases low with l|e
  · exact lt_trans lt l
  rw [← e]; exact lt

/-- Arbitrarily large integer multiples of any positive real exist,
including when every displayed whole-number digit of the input is zero. -/
theorem archimedean (x : Real) {y : Real} (pos : 0 < y) : ∃ z, x < multiple z y := by
  obtain ⟨i,lt⟩ := digits_lt pos
  rw [digits_zero] at lt
  have h : 2 ≤ y.digits (i+1) := by have := digit_bounds y i; omega
  let z := (x.digits (i+1)).natAbs + 1
  have hmul := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ (z:Int) by omega)
  have bound := digits_multiple z y (i+1)
  refine ⟨z,(lt_iff_not_le ..).mpr (fun e => ?_)⟩
  have := digits_mono e (i+1)
  dsimp [z] at *
  omega

def Quotient (x y : Real) (q : Int) : Prop :=
  (0 < y ∧ multiple q y ≤ x ∧ x < multiple (q+1) y) ∨
  (y < 0 ∧ x ≤ multiple q y ∧ multiple (q+1) y < x)

theorem positive_quotient (x : Real) {y : Real} (pos : 0 < y) : ∃ q, Quotient x y q := by
  obtain ⟨a,ha⟩ := archimedean (-x) pos
  obtain ⟨b,hb⟩ := archimedean x pos
  have low : multiple (-a) y ≤ x := by
    rw [multiple_neg]
    have h := (neg_lt (multiple a y) (-x)).mpr ha
    rw [neg_neg] at h
    exact .inl h
  have high (i : Int) (h : multiple i y ≤ x) : i ≤ b := by
    apply Int.le_of_not_gt
    intro e
    exact (lt_iff_not_le ..).mp (lt_trans hb (multiple_lt pos e)) h
  obtain ⟨q,p,last⟩ := greatest (fun i => multiple i y ≤ x) ⟨_,low⟩ ⟨_,high⟩
  exact ⟨q,.inl ⟨pos,p,(lt_iff_not_le ..).mpr (fun h => by have := last (q+1) h; omega)⟩⟩

theorem quotient_exists (x y : Real) (nonzero : y ≠ 0) : ∃ q, Quotient x y q := by
  rcases trichotomy 0 y with p|e|g
  · exact positive_quotient x p
  · exact False.elim (nonzero e.symm)
  have neg : 0 < -y := by simpa only [neg_zero] using (neg_lt 0 y).mpr g
  obtain ⟨q,h⟩ := positive_quotient (-x) neg
  rcases h with ⟨_,low,high⟩|⟨e,_⟩
  · rw [neg_multiple,multiple_neg,neg_le] at low
    rw [neg_multiple,multiple_neg,neg_lt] at high
    exact ⟨q,.inr ⟨g,low,high⟩⟩
  exact False.elim (lt_irrefl _ (lt_trans neg e))

theorem quotient_unique {x y : Real} {p q : Int} (a : Quotient x y p) (b : Quotient x y q) :
    p = q := by
  have atMost {i j : Int} (h : Quotient x y i) (g : Quotient x y j) : i ≤ j := by
    apply Int.le_of_not_gt
    intro gt
    rcases h with ⟨pos,l,_⟩|⟨neg,l,_⟩ <;> rcases g with ⟨p,_,u⟩|⟨n,_,u⟩
    · exact (lt_iff_not_le ..).mp u (le_trans (multiple_le (.inl pos) (by omega)) l)
    · exact lt_irrefl _ (lt_trans pos n)
    · exact lt_irrefl _ (lt_trans p neg)
    have ny : 0 < -y := by simpa only [neg_zero] using (neg_lt 0 y).mpr neg
    have le := multiple_le (.inl ny) (show j+1 ≤ i by omega)
    rw [neg_multiple,multiple_neg,neg_multiple,multiple_neg,neg_le] at le
    exact (lt_iff_not_le ..).mp u (le_trans l le)
  exact Int.le_antisymm (atMost a b) (atMost b a)

/-- ECMAScript mathematical modulo, defined only for finite inputs and
nonzero divisors. The quotient is the mathematical floor of x / y. -/
noncomputable def modulo (x y : Real) (nonzero : y ≠ 0) : Real :=
  x - multiple (quotient_exists x y nonzero).choose y

def Modulo (x y k : Real) : Prop :=
  ((0 < y ∧ 0 ≤ k) ∨ (y < 0 ∧ k ≤ 0)) ∧
  k.abs < y.abs ∧ ∃ q : Int, x-k = multiple q y

theorem sub_sub (x y : Real) : x - (x - y) = y := by
  have e : x - (x-y) + (x-y) = y + (x-y) := by
    rw [sub_add_cancel,add_comm y,sub_add_cancel]
  simpa only [add_assoc,add_neg,add_zero] using congrArg (· + -(x-y)) e

theorem modulo_spec (x y : Real) (nonzero : y ≠ 0) : Modulo x y (modulo x y nonzero) := by
  let q := (quotient_exists x y nonzero).choose
  have h : Quotient x y q := (quotient_exists x y nonzero).choose_spec
  change Modulo x y (x - multiple q y)
  refine ⟨?_,?_,q,sub_sub ..⟩
  · rcases h with ⟨pos,l,_⟩|⟨neg,l,_⟩
    · exact .inl ⟨pos,by rw [le_sub_iff,zero_add]; exact l⟩
    · exact .inr ⟨neg,by rw [sub_le_iff,zero_add]; exact l⟩
  · rcases h with ⟨pos,l,u⟩|⟨neg,l,u⟩
    · rw [abs_nonnegative (by rw [le_sub_iff,zero_add]; exact l),abs_nonnegative (.inl pos),
        sub_lt_iff,add_comm]
      rw [multiple_add,multiple_one] at u
      exact u
    · have low : x - multiple q y ≤ 0 := by rw [sub_le_iff,zero_add]; exact l
      rw [abs_negative neg]
      rcases low with lt|eq
      · rw [abs_negative lt,neg_lt,lt_sub_iff,add_comm]
        rw [multiple_add,multiple_one] at u
        exact u
      rw [eq,abs_nonnegative (le_refl _)]
      simpa only [neg_zero] using (neg_lt 0 y).mpr neg

theorem modulo_unique {x y k : Real} (h : Modulo x y k) (nz : y ≠ 0) :
    modulo x y nz = k := by
  obtain ⟨sign,mag,q,e⟩ := h
  have eq : x - multiple q y = k := by rw [← e,sub_sub]
  have spec : Quotient x y q := by
    rcases sign with ⟨p,l⟩|⟨n,l⟩
    · rw [abs_nonnegative l,abs_nonnegative (.inl p),← eq,sub_lt_iff,add_comm] at mag
      rw [← eq,le_sub_iff,zero_add] at l
      exact .inl ⟨p,l,by rw [multiple_add,multiple_one]; exact mag⟩
    · have low : y < k := by
        rcases l with lt | rfl
        · rwa [abs_negative lt,abs_negative n,neg_lt] at mag
        exact n
      rw [← eq,lt_sub_iff,add_comm] at low
      rw [← eq,sub_le_iff,zero_add] at l
      exact .inr ⟨n,l,by rw [multiple_add,multiple_one]; exact low⟩
  rw [modulo,quotient_unique (quotient_exists x y nz).choose_spec spec,eq]

theorem floor_quotient (x : Real) : Quotient x (ofInt 1) x.floor := by
  have one : 0 < ofInt 1 := (ofInt_lt 0 1).mpr (by decide)
  refine .inl ⟨one,?_,?_⟩
  · rw [multiple_ofInt,Int.mul_one,← floor_spec]; exact Int.le_refl _
  · rw [multiple_ofInt,Int.mul_one,lt_iff_not_le,← floor_spec]; omega

theorem floor_modulo (x : Real) (h : ofInt 1 ≠ 0) :
    ofInt x.floor = x - modulo x (ofInt 1) h := by
  rw [modulo,quotient_unique (quotient_exists x _ h).choose_spec (floor_quotient x),
    sub_sub,multiple_ofInt,Int.mul_one]

theorem ceil_neg (x : Real) : x.ceil = -(-x).floor := by
  have le (z : Int) : x.ceil ≤ z ↔ -(-x).floor ≤ z := by
    rw [ceil_spec,show -(-x).floor ≤ z ↔ -z ≤ (-x).floor by omega,floor_spec,ofInt_neg,neg_le]
  exact Int.le_antisymm ((le _).mpr (Int.le_refl _)) ((le _).mp (Int.le_refl _))

theorem truncate_eq_negative {x : Real} (h : x < 0) : x.truncate = -(-x).floor := by
  have e := (lt_boundary x 0).mp h
  rw [truncate,ite_eq_left e,ceil_neg]

end Ecma262.ValueDomain.Real
