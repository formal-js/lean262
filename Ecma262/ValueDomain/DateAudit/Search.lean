module

public import Ecma262.RoundingProof.Grid

@[expose] public section

/-!
Search for the last binary64 integral millisecond in a closed interval.
Scanning down from an integer endpoint can be arbitrarily costly when
the offset is unconstrained. Search instead among signed finite binary64
ranks. The output includes proofs of membership and maximality, or a
proof of absence. The reference descending search agrees on every input.
-/

namespace Ecma262.TimeZone

def instantTicks : Number → Int
  | .finite sign magnitude => Number.signed sign (Number.ticks magnitude)
  | _ => 0

def integralMillisecond (ms : Int) : Prop :=
  (Number.ofInt ms).isFinite ∧ instantTicks (Number.ofInt ms) = ms * Number.scale

/-- The result of searching for an integer maximum. Failure carries a
proof of emptiness, including when no earlier in-range instant exists. -/
inductive Latest (P : Int → Prop) where
  | found (ms : Int) (valid : P ms) (latest : ∀ i, P i → i ≤ ms)
  | absent (empty : ∀ i, ¬ P i)

def Latest.equiv {P Q : Int → Prop} (v : Latest P) (e : ∀ i, P i ↔ Q i) : Latest Q :=
  match v with
  | .found ms h g => .found ms ((e ms).mp h) (fun i p => g i ((e i).mpr p))
  | .absent h => .absent (fun i p => h i ((e i).mpr p))

def Latest.combine {P Q : Int → Prop} (u : Latest P) (v : Latest Q) :
    Latest (fun i => P i ∨ Q i) :=
  match u,v with
  | .absent g,.absent h => .absent (fun i p => p.elim (g i) (h i))
  | .found a p f,.absent h =>
    .found a (.inl p) (fun i q => q.elim (f i) (fun d => False.elim (h i d)))
  | .absent h,.found b q g =>
    .found b (.inr q) (fun i p => p.elim (fun d => False.elim (h i d)) (g i))
  | .found a p f,.found b q g =>
    if le : a ≤ b then
      .found b (.inr q) (fun i h => h.elim (fun d => Int.le_trans (f i d) le) (g i))
    else .found a (.inl p) (fun i h => h.elim (f i) (fun d => Int.le_trans (g i d) (by omega)))

instance (i : Int) : Decidable (integralMillisecond i) := by
  unfold integralMillisecond
  infer_instance

def inRange (a b i : Int) := integralMillisecond i ∧ a ≤ i ∧ i ≤ b

/-- Reference search by descending integers. The runtime uses the
proved-equivalent rank search below. -/
def lastIntegral (a b : Int) : Latest (inRange a b) :=
  if small : b < a then .absent (by unfold inRange; intros;omega)
  else if h : integralMillisecond b then .found b ⟨h,by omega,Int.le_refl _⟩ (fun _ p => p.2.2)
  else (lastIntegral a (b-1)).equiv (by
    intro i
    unfold inRange
    by_cases e : i = b
    · subst i; simp [h]
    refine and_congr_right fun _ => ?_
    omega)
termination_by (b-a+1).toNat
decreasing_by omega

set_option exponentiation.threshold 2200
theorem scale_pos : 0 < (Number.scale : Int) := Number.scale_int_pos

end Ecma262.TimeZone

namespace Ecma262.ValueDomain.DateAudit.Search
open TimeZone Number.Rounding
open Number (ticks scale)
set_option exponentiation.threshold 2200

/-- Signed ranks share a single rank at zero and increase strictly
through both signs of the finite binary64 numbers. -/
def coord (j : Int) : Int := if j < 0 then -(grid j.natAbs : Int) else grid j.natAbs

theorem mono {i j : Int} (e : i ≤ j) : coord i ≤ coord j := by
  unfold coord
  split <;> split
  · have := grid_mono (j := j.natAbs) (k := i.natAbs) (by omega)
    omega
  · omega
  · omega
  have := grid_mono (j := i.natAbs) (k := j.natAbs) (by omega)
  omega

def extent : Int := (limit : Int) - 1
def cut (n i : Int) := -extent ≤ i ∧ i ≤ extent ∧ coord i ≤ n

def bisect (n lo hi : Int) (l : -extent ≤ lo) (g : hi ≤ extent)
    (ordered : lo ≤ hi) (a : coord lo ≤ n) (b : ∀ i, cut n i → i ≤ hi) : Latest (cut n) :=
  if e : hi ≤ lo then .found lo ⟨l,by omega,a⟩ (fun i p => by have := b i p;omega)
  else
    let mid := (lo+hi+1)/2
    if h : coord mid ≤ n then bisect n mid hi (by unfold mid;omega) g (by unfold mid;omega) h b
    else bisect n lo (mid-1) l (by unfold mid;omega) (by unfold mid;omega) a (by
      intro i p
      have lt : i < mid := by
        apply Int.lt_of_not_ge
        intro upper
        exact h (Int.le_trans (mono upper) p.2.2)
      omega)
termination_by (hi-lo).toNat
decreasing_by all_goals omega

def greatestRank (n : Int) : Latest (cut n) :=
  if h : coord (-extent) ≤ n then
    bisect n (-extent) extent (Int.le_refl _) (Int.le_refl _) (by decide) h (fun _ p => p.2.1)
  else .absent (fun _ p => h (Int.le_trans (mono p.1) p.2.2))

theorem rank_of_ms (i : Int) (h : integralMillisecond i) :
    ∃ j, -extent ≤ j ∧ j ≤ extent ∧ coord j = i * scale := by
  obtain ⟨f,e⟩ := h
  generalize Number.ofInt i = x at f e
  cases x with
  | nan | inf => contradiction
  | finite s m =>
    have p : m.val < limit := m.isLt
    refine ⟨Number.signed s m.val,?_⟩
    rw [← e]
    unfold coord extent
    cases s <;> simp only [instantTicks,Number.signed,ite_true,Bool.false_eq_true,ite_false,
      Int.natAbs_neg,Int.natAbs_natCast,grid_finite]
    · split <;> omega
    split
    · omega
    next small =>
      have z : m = 0 := Fin.ext (by change m.val = 0;omega)
      rw [z,show ticks 0 = 0 by decide,show (0:Magnitude).val = 0 from rfl]
      omega

theorem representable {i j : Int} (a : -extent ≤ j) (b : j ≤ extent)
    (g : coord j = i*scale) : integralMillisecond i := by
  unfold extent at a b
  let m : Magnitude := ⟨j.natAbs,show j.natAbs < limit by omega⟩
  have e : ticks m = i.natAbs * scale := by
    have eq := congrArg Int.natAbs g
    unfold coord at eq
    split at eq <;> simp only [Int.natAbs_neg,Int.natAbs_natCast,Int.natAbs_mul] at eq
      <;> exact eq
  unfold integralMillisecond
  rw [Number.ofInt,← e,Number.round_ticks_identity]
  refine ⟨rfl,?_⟩
  simp only [instantTicks,Number.signed,decide_eq_true_eq,e,Int.natCast_mul]
  split
  · rw [← Int.neg_mul,show -(i.natAbs:Int) = i by omega]
  rw [show (i.natAbs:Int) = i by omega]

theorem step_dvd (k : Nat) : 2^(k / 2^52 - 1) ∣ grid k := by
  unfold grid
  split
  next h => simp [h]
  exact Nat.dvd_mul_left _ _

/-- Consecutive coordinates are multiples of their distance, including
the transition from -1 to 0. -/
theorem spacing (j : Int) :
    ∃ e : Nat, coord (j+1) = coord j + ↑(2^e:Nat) ∧ ↑(2^e:Nat) ∣ coord j := by
  by_cases neg : j < 0
  · let k := (j+1).natAbs
    have first : coord j = -(grid (k+1) : Int) := by
      rw [coord,ite_eq_left neg,show j.natAbs = k+1 by unfold k;omega]
    have second : coord (j+1) = -(grid k : Int) := by
      rw [coord]
      split
      · rfl
      next h => simp [k,show j+1 = 0 by omega,grid_zero]
    refine ⟨k / 2^52 - 1,?_⟩
    rw [first,second,grid_step]
    exact ⟨by omega,Int.dvd_neg.mpr (Int.natCast_dvd_natCast.mpr
      (Nat.dvd_add (step_dvd k) (Nat.dvd_refl _)))⟩
  refine ⟨j.natAbs / 2^52 - 1,?_⟩
  rw [coord,ite_eq_right (by omega),coord,ite_eq_right neg,
    show (j+1).natAbs = j.natAbs + 1 by omega,grid_step,Int.natCast_add]
  exact ⟨rfl,Int.natCast_dvd_natCast.mpr (step_dvd _)⟩

/-- The nearest rank from below an integral bound is integral. If its
spacing is at least 1 ms this follows by divisibility. With finer
spacing the bound itself must be on the grid. -/
theorem rank_whole {b j : Int} (p : cut (b*scale) j)
    (best : ∀ k, cut (b*scale) k → k ≤ j) :
    coord j = coord j / scale * scale := by
  refine (Int.ediv_mul_cancel ?_).symm
  by_cases last : j = extent
  · subst j;decide +kernel
  obtain ⟨e,next,d⟩ := spacing j
  by_cases big : 1074 ≤ e
  · exact Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 big)) d
  have below : coord j ≤ b*scale := p.2.2
  have above : b*scale < coord (j+1) := by
    apply Int.lt_of_not_ge
    intro contra
    have := best (j+1) ⟨by have := p.1;omega,by have := p.2.1;omega,contra⟩
    omega
  have dv : ↑(2^e:Nat) ∣ b*(scale : Int) :=
    Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (show e ≤ 1074 by omega)))
      (Int.dvd_mul_left _ _)
  by_cases eq : coord j = b*scale
  · rw [eq];exact Int.dvd_mul_left _ _
  have := Int.le_of_dvd (by omega) (Int.dvd_sub dv d)
  omega

def latest (a b : Int) : Latest (inRange a b) :=
  if bad : b < a then .absent (by unfold inRange;intro;omega)
  else if whole : integralMillisecond b then .found b ⟨whole,by omega,Int.le_refl _⟩ (fun _ p => p.2.2)
  else
    match greatestRank (b*scale) with
    | .absent impossible => .absent (by
        rintro i ⟨g,_,upper⟩
        obtain ⟨j,l,h,e⟩ := rank_of_ms _ g
        exact impossible j ⟨l,h,e ▸ Int.mul_le_mul_of_nonneg_right upper
          (Int.le_of_lt TimeZone.scale_pos)⟩)
    | .found j p best =>
      let i := coord j / scale
      have e : coord j = i*scale := rank_whole p best
      have h : i ≤ b := (Int.mul_le_mul_right TimeZone.scale_pos).mp
        (by rw [← e]; exact p.2.2)
      have max (k : Int) (ok : inRange a b k) : k ≤ i := by
        obtain ⟨r,l,u,g⟩ := rank_of_ms _ ok.1
        have small : coord r ≤ b*scale := by
          rw [g]
          exact Int.mul_le_mul_of_nonneg_right ok.2.2 (Int.le_of_lt TimeZone.scale_pos)
        have le := mono (best r ⟨l,u,small⟩)
        rw [e,g] at le
        exact (Int.mul_le_mul_right TimeZone.scale_pos).mp le
      if low : a ≤ i then .found i ⟨representable p.1 p.2.1 e,low,h⟩ max
      else .absent (fun k ok => low (Int.le_trans ok.2.1 (max k ok)))

theorem unique {P : Int → Prop} (a b : Latest P) : a = b := by
  cases a with
  | absent f =>
    cases b with
    | absent => rfl
    | found i v _ => exact False.elim (f i v)
  | found i v h =>
    cases b with
    | absent f => exact False.elim (f i v)
    | found j x y =>
      have e := Int.le_antisymm (h _ x) (y _ v)
      subst j;rfl

theorem latest_eq (a b : Int) : latest a b = lastIntegral a b := unique ..

def get {P : Int → Prop} : Latest P → Option Int
  | .absent _ => none
  | .found i _ _ => some i

end Ecma262.ValueDomain.DateAudit.Search
