module

public import Ecma262.Memory.Waiters
public import Ecma262.RoundingProof
public import Ecma262.Rounding
public import Ecma262.Conversion

@[expose] public section

namespace Ecma262.ValueDomain
open Memory.Waiters (Fraction)
open Number Number.Rounding

set_option exponentiation.threshold 2200

/-- Canonical binary real expansion. The integer part is the floor in
units of 2⁻¹⁰⁷⁵. Fraction.bitAt gives **all** subsequent digits, using
the expansion without a tail of ones. Negative reals use the same
floor convention, so e.g. −¼ tick is ⟨−1, .100…⟩. -/
structure Real where
  halves : Int
  fraction : Fraction := .zero

inductive ExtendedReal where
  | finite (x : Real)
  | inf (negative : Bool)

theorem fraction_ext {a b : Fraction} (h : ∀ i, a.bitAt i = b.bitAt i) : a = b := by
  cases a with | mk f s p _ =>
    cases b with | mk g t q _ =>
      change ∀ i, f i = g i at h
      have hz : f = g := funext h
      subst g
      have eq : s = t := Bool.eq_iff_iff.mpr (p.trans q.symm)
      subst t
      rfl

theorem fraction_zero_iff (a : Fraction) : a = .zero ↔ a.nonzero = false := by
  constructor
  · rintro rfl; rfl
  intro h
  apply fraction_ext
  intro i
  change a.bitAt i = false
  cases e : a.bitAt i
  · rfl
  have := a.positive.mpr ⟨i,e⟩
  exact this.symm.trans h

/-- Order by the first unequal digit, with no termination assumption
on the expansion. -/
def digitLT (a b : Fraction) : Prop :=
  ∃ i, (∀ j, j < i → a.bitAt j = b.bitAt j) ∧ a.bitAt i = false ∧ b.bitAt i = true

theorem digitLT.trans {a b c : Fraction} (ab : digitLT a b) (bc : digitLT b c) :
    digitLT a c := by
  obtain ⟨i,p,f,t⟩ := ab
  obtain ⟨k,q,f',t'⟩ := bc
  by_cases h : i < k
  · exact ⟨i,fun j hj => (p j hj).trans (q j (by omega)), f,(q i h).symm.trans t⟩
  have ne : i ≠ k := by rintro rfl; simp [t] at f'
  exact ⟨k,fun j hj => (p j (by omega)).trans (q j hj), (p k (by omega)).trans f', t'⟩

theorem digitLT.trichotomy (a b : Fraction) : digitLT a b ∨ a = b ∨ digitLT b a := by
  by_cases h : ∀ i, a.bitAt i = b.bitAt i
  · exact .inr (.inl (fraction_ext h))
  have first : ∃ i, a.bitAt i ≠ b.bitAt i ∧ ∀ j, j < i → a.bitAt j = b.bitAt j := by
    have someDigit := Classical.not_forall.mp h
    obtain ⟨i,hi⟩ := someDigit
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases earlier : ∃ j, j < i ∧ a.bitAt j ≠ b.bitAt j
      · obtain ⟨j,hj,neq⟩ := earlier; exact ih j hj neq
      · exact ⟨i,hi,fun j hj => Classical.byContradiction (fun ne => earlier ⟨j,hj,ne⟩)⟩
  obtain ⟨i,neq,prev⟩ := first
  cases a' : a.bitAt i <;> cases b' : b.bitAt i
  · exact False.elim (neq (a'.trans b'.symm))
  · exact .inl ⟨i,prev,a',b'⟩
  · exact .inr (.inr ⟨i,fun j hj => (prev j hj).symm,b',a'⟩)
  · exact False.elim (neq (a'.trans b'.symm))

namespace Real

def boundary (i : Int) : Real := ⟨i,.zero⟩
def ofTicks (n : Int) : Real := boundary (2*n)
def ofInt (z : Int) : Real := ofTicks (z * scale)

instance : LT Real where
  lt a b := a.halves < b.halves ∨ (a.halves = b.halves ∧ digitLT a.fraction b.fraction)
instance : LE Real where le a b := a < b ∨ a = b

theorem lt_trans {a b c : Real} (h : a < b) (g : b < c) : a < c := by
  rcases h with h | ⟨h,d⟩ <;> rcases g with g | ⟨g,e⟩
  · exact .inl (Int.lt_trans h g)
  · exact .inl (by omega)
  · exact .inl (by omega)
  exact .inr ⟨h.trans g,d.trans e⟩

theorem lt_irrefl (x : Real) : ¬ x < x := by
  rintro (h|⟨_,i,_,f,t⟩)
  · exact Int.lt_irrefl _ h
  simp [t] at f

theorem trichotomy (x y : Real) : x < y ∨ x = y ∨ y < x := by
  by_cases h : x.halves = y.halves
  · rcases digitLT.trichotomy x.fraction y.fraction with d | e | d
    · exact .inl (.inr ⟨h,d⟩)
    · right; left; cases x; cases y; simp only [mk.injEq]; exact ⟨h,e⟩
    · exact .inr (.inr (.inr ⟨h.symm,d⟩))
  by_cases t : x.halves < y.halves
  · exact .inl (.inl t)
  exact .inr (.inr (.inl (by omega)))


theorem lt_boundary (x : Real) (i : Int) : x < boundary i ↔ x.halves < i := by
  constructor
  · rintro (lt | ⟨_,_,_,_,bad⟩)
    · exact lt
    contradiction
  exact Or.inl

theorem eq_boundary (x : Real) (i : Int) :
    x = boundary i ↔ x.halves = i ∧ x.fraction.nonzero = false := by
  cases x
  simp [boundary, fraction_zero_iff]

theorem boundary_le (i : Int) (x : Real) : boundary i ≤ x ↔ i ≤ x.halves := by
  constructor
  · rintro ((h|⟨h,_⟩)|rfl)
    · exact Int.le_of_lt h
    · exact Int.le_of_eq h
    exact Int.le_refl _
  intro hi
  rcases trichotomy (boundary i) x with h | h | h
  · exact .inl h
  · exact .inr h
  exact False.elim (Int.not_le_of_gt ((lt_boundary ..).mp h) hi)

theorem boundary_lt (i : Int) (x : Real) :
    boundary i < x ↔ i < x.halves ∨ (i = x.halves ∧ x.fraction.nonzero = true) := by
  constructor
  · rintro (h|⟨e,j,_,_,t⟩)
    · exact .inl h
    exact .inr ⟨e,x.fraction.positive.mpr ⟨j,t⟩⟩
  intro h
  have le := (boundary_le i x).mpr (by rcases h with h|⟨h,_⟩ <;> omega)
  rcases le with lt | eq
  · exact lt
  have := (eq_boundary x i).mp eq.symm
  simp [this.1,this.2] at h

/-- This integer classifier records precisely the comparisons with all
half-tick boundaries. Its odd values indicate open intervals, not ties.
All midpoints in the binary64 selection set are such boundaries. -/
def classifier (x : Real) := 2 * x.halves + if x.fraction.nonzero then 1 else 0

theorem classifier_lt (x : Real) (i : Int) : classifier x < 2*i ↔ x < boundary i := by
  rw [lt_boundary]
  unfold classifier
  split <;> omega

theorem classifier_eq (x : Real) (i : Int) : classifier x = 2*i ↔ x = boundary i := by
  rw [eq_boundary]
  cases h : x.fraction.nonzero <;> simp [classifier,h] <;> omega

theorem classifier_gt (x : Real) (i : Int) : 2*i < classifier x ↔ boundary i < x := by
  rw [boundary_lt]
  cases h : x.fraction.nonzero <;> simp [classifier,h] <;> omega

/-- For points a and b in ticks, the open set of reals strictly
nearer a is the half-line on a's side of the midpoint. -/
def closer (x : Real) (a b : Int) : Prop :=
  (a < b ∧ x < boundary (a+b)) ∨ (b < a ∧ boundary (a+b) < x)

theorem closer_iff (x : Real) (a b : Int) :
    closer x a b ↔ (classifier x - a*4).natAbs < (classifier x - b*4).natAbs := by
  rw [closer,← classifier_lt,← classifier_gt]
  omega

theorem tie_iff (x : Real) {a b : Int} (diff : b ≠ a) :
    x = boundary (a+b) ↔ (classifier x - a*4).natAbs = (classifier x - b*4).natAbs := by
  rw [← classifier_eq]
  omega

def toNumber (x : Real) : Number :=
  roundTicks (decide (x.classifier < 0)) x.classifier.natAbs 4 (by decide)

/-- Rounding on the complete real domain, including non-rational
inputs. Compare directly to each candidate of the Number Type clause.
The output uses the sign of the actual real input when zero wins. -/
theorem nearest_even (x : Real) :
    ∃ k : Int, Candidate (coordinate k) (significand k.natAbs) ∧
      materialize x.halves k = x.toNumber ∧
      ∀ (y : Int) (m : Nat), Candidate y m → y ≠ coordinate k →
        x.closer (coordinate k) y ∨
        (x = boundary (coordinate k + y) ∧ significand k.natAbs % 2 = 0 ∧ m % 2 = 1) := by
  obtain ⟨k,best,out⟩ := roundTicks_correct x.classifier 4 (by decide)
  have sign : x.classifier < 0 ↔ x.halves < 0 := by
    simpa using (classifier_lt x 0).trans (lt_boundary x 0)
  refine ⟨k,candidate_of_rank k best.1,?_,?_⟩
  · unfold toNumber
    rw [← out]
    simp only [materialize, sign]
  intro y m candidate diff
  rw [closer_iff, tie_iff _ diff]
  obtain ⟨j,hj,rfl,rfl⟩ := (candidate_iff y m).mp candidate
  exact best.2 j hj (fun e => diff (congrArg coordinate e))

theorem ofTicks_inj {i j : Int} : ofTicks i = ofTicks j ↔ i = j := by
  constructor
  · intro h
    have : 2*i = 2*j := congrArg Real.halves h
    omega
  exact fun h => congrArg ofTicks h

theorem scale_pos : 0 < (scale : Int) := Number.scale_int_pos

theorem ofInt_inj {i j : Int} : ofInt i = ofInt j ↔ i = j := by
  rw [ofInt, ofInt, ofTicks_inj]
  exact ⟨Int.eq_of_mul_eq_mul_right (Int.ne_of_gt scale_pos),fun h => by rw [h]⟩

theorem toNumber_ofTicks (i : Int) :
    (ofTicks i).toNumber = roundTicks (decide (i < 0)) i.natAbs 1 (by decide) := by
  have cl : (ofTicks i).classifier = i*4 := by
    change 2*(2*i)+0 = i*4
    omega
  have scale4 := roundTicks_scaled (decide (i < 0)) i.natAbs 1 4 (by decide) (by decide)
  have s : i * 4 < 0 ↔ i < 0 := by omega
  simpa only [toNumber,cl,s,Int.natAbs_mul,show (4:Int).natAbs = 4 by rfl, Nat.one_mul] using scale4

theorem toNumber_ofInt (z : Int) : (ofInt z).toNumber = Number.ofInt z := by
  have sign : z * (scale : Int) < 0 ↔ z < 0 :=
    ⟨fun h => Int.lt_of_not_ge (fun hn => Int.not_le_of_gt h
        (Int.mul_nonneg hn (Int.le_of_lt scale_pos))),
      fun h => Int.mul_neg_of_neg_of_pos h scale_pos⟩
  simp only [ofInt, toNumber_ofTicks, Number.ofInt, Int.natAbs_mul, Int.natAbs_natCast, sign]

def floor (x : Real) : Int := x.halves / ((scale : Int)*2)

theorem floor_spec (x : Real) (z : Int) : z ≤ x.floor ↔ ofInt z ≤ x := by
  rw [floor,Int.le_ediv_iff_mul_le (Int.mul_pos scale_pos (by decide)),ofInt,ofTicks,boundary_le,
      ← Int.mul_assoc z _ 2, Int.mul_comm (z*_) 2]

theorem floor_ofInt (z : Int) : (ofInt z).floor = z := by
  have e : (ofInt z).halves = z * ((scale : Int)*2) := by
    change 2 * (z * scale) = _
    rw [← Int.mul_assoc z _ 2, Int.mul_comm (z*_) 2]
  exact (congrArg (· / ((scale : Int)*2)) e).trans
    (Int.mul_ediv_cancel _ (Int.ne_of_gt (Int.mul_pos scale_pos (by decide))))

def ceil (x : Real) : Int := if x.halves = (ofInt x.floor).halves ∧
    x.fraction.nonzero = false then x.floor else x.floor + 1

theorem ceil_spec (x : Real) (z : Int) : x.ceil ≤ z ↔ x ≤ ofInt z := by
  have low : x < ofInt z ↔ x.floor < z := by
    rw [floor, Int.ediv_lt_iff_lt_mul (Int.mul_pos scale_pos (by decide)), ofInt, ofTicks,
      lt_boundary, ← Int.mul_assoc z _ 2, Int.mul_comm (z*_) 2]
  change x.ceil ≤ z ↔ x < ofInt z ∨ x = ofInt z
  rw [low]
  have eq : x = ofInt x.floor ↔ x.halves = (ofInt x.floor).halves ∧ x.fraction.nonzero = false :=
    eq_boundary _ _
  unfold ceil
  split
  next h =>
    have : x = ofInt x.floor := eq.mpr h
    constructor
    · intro h'; rcases Int.lt_or_eq_of_le h' with lt|rfl
      · exact .inl lt
      exact .inr this
    · rintro (lt|h')
      · omega
      exact Int.le_of_eq (ofInt_inj.mp (this.symm.trans h'))
  next h =>
    constructor
    · intro lt; left; omega
    rintro (lt|h')
    · omega
    subst x
    exact False.elim (h (eq.mp (by rw [floor_ofInt])))

def truncate (x : Real) := if x.halves < 0 then x.ceil else x.floor

theorem truncate_spec (x : Real) :
    (x < ofInt 0 ∧ ∀ z : Int, x.truncate ≤ z ↔ x ≤ ofInt z) ∨
    (ofInt 0 ≤ x ∧ ∀ z : Int, z ≤ x.truncate ↔ ofInt z ≤ x) := by
  by_cases h : x.halves < 0
  · refine .inl ⟨?_,fun z => by rw [truncate,ite_eq_left h,ceil_spec]⟩
    simpa [ofInt,ofTicks,lt_boundary] using h
  refine .inr ⟨?_,fun z => by rw [truncate,ite_eq_right h,floor_spec]⟩
  simpa [ofInt,ofTicks,boundary_le] using Int.le_of_not_gt h

end Real


namespace ExtendedReal

def toNumber : ExtendedReal → Number
  | .inf neg => .inf neg
  | .finite x => x.toNumber

def lt : ExtendedReal → ExtendedReal → Prop
  | .inf a, .inf b => a = true ∧ b = false
  | .inf a, .finite _ => a = true
  | .finite _, .inf b => b = false
  | .finite x, .finite y => x < y

instance : LT ExtendedReal where lt := lt
instance : LE ExtendedReal where le x y := x < y ∨ x = y

theorem lt_trans {a b c : ExtendedReal} (h : a < b) (g : b < c) : a < c := by
  change lt a b at h
  change lt b c at g
  change lt a c
  cases a <;> cases b <;> cases c <;> simp_all [lt]
  exact Real.lt_trans h g

theorem lt_irrefl (x : ExtendedReal) : ¬ x < x := by
  change ¬ lt x x
  cases x <;> simp [lt,Real.lt_irrefl]

theorem trichotomy (x y : ExtendedReal) : x < y ∨ x = y ∨ y < x := by
  change lt x y ∨ x = y ∨ lt y x
  cases x <;> cases y <;> simp [lt]
  all_goals first | exact Real.trichotomy _ _ | grind

theorem le_total (x y : ExtendedReal) : x ≤ y ∨ y ≤ x := by
  rcases trichotomy x y with l|e|g
  · exact .inl (.inl l)
  · exact .inl (.inr e)
  · exact .inr (.inl g)

theorem le_trans {a b c : ExtendedReal} (h : a ≤ b) (g : b ≤ c) : a ≤ c := by
  rcases h with h | rfl
  · rcases g with g | rfl
    · exact .inl (lt_trans h g)
    exact .inl h
  exact g

/-- Nonempty finite families. No decidability assumption on a comparison
of arbitrary real numbers is required of the host. -/
noncomputable def minimum (x : ExtendedReal) : List ExtendedReal → ExtendedReal
  | [] => x
  | y :: ys => by classical exact minimum (if x ≤ y then x else y) ys

noncomputable def maximum (x : ExtendedReal) : List ExtendedReal → ExtendedReal
  | [] => x
  | y :: ys => by classical exact maximum (if y ≤ x then x else y) ys

theorem minimum_spec (x : ExtendedReal) (xs : List ExtendedReal) :
    minimum x xs ∈ x::xs ∧ ∀ y ∈ x::xs, minimum x xs ≤ y := by
  classical
  induction xs generalizing x with
  | nil => exact ⟨.head _,by simp [minimum]; exact .inr rfl⟩
  | cons y ys ih =>
    have ⟨m,low⟩ := ih (if x ≤ y then x else y)
    have ex : (if x ≤ y then x else y) ≤ x :=
      by split; exact .inr rfl; exact (le_total x y).resolve_left (by assumption)
    have ey : (if x ≤ y then x else y) ≤ y := by split; assumption; exact .inr rfl
    rw [minimum]
    constructor
    · rcases List.mem_cons.mp m with e | e
      · rw [e]; split <;> simp
      exact .tail _ (.tail _ e)
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl|rfl|hm
    · exact le_trans (low _ (.head _)) ex
    · exact le_trans (low _ (.head _)) ey
    · exact low _ (.tail _ hm)

theorem maximum_spec (x : ExtendedReal) (xs : List ExtendedReal) :
    maximum x xs ∈ x::xs ∧ ∀ y ∈ x::xs, y ≤ maximum x xs := by
  classical
  induction xs generalizing x with
  | nil => exact ⟨.head _,by simp [maximum]; exact .inr rfl⟩
  | cons y ys ih =>
    have ⟨m,high⟩ := ih (if y ≤ x then x else y)
    have ex : x ≤ (if y ≤ x then x else y) :=
      by split; exact .inr rfl; exact (le_total y x).resolve_left (by assumption)
    have ey : y ≤ (if y ≤ x then x else y) := by split; assumption; exact .inr rfl
    rw [maximum]
    constructor
    · rcases List.mem_cons.mp m with e | e
      · rw [e]; split <;> simp
      exact .tail _ (.tail _ e)
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl|rfl|hm
    · exact le_trans ex (high _ (.head _))
    · exact le_trans ey (high _ (.head _))
    · exact high _ (.tail _ hm)

noncomputable def clamp (x : ExtendedReal) (a b : Real) (_ : a ≤ b) : ExtendedReal := by
  classical exact if x < .finite a then .finite a else if .finite b < x then .finite b else x

theorem clamp_spec (x : ExtendedReal) (a b : Real) (h : a ≤ b) :
    .finite a ≤ x.clamp a b h ∧ x.clamp a b h ≤ .finite b := by
  have ordered : finite a ≤ finite b := by
    rcases h with l | rfl
    · exact .inl l
    exact .inr rfl
  unfold clamp
  split
  · exact ⟨.inr rfl,ordered⟩
  next above =>
    split
    · exact ⟨ordered,.inr rfl⟩
    next below =>
      constructor
      · rcases (le_total x (finite a)) with (l|e)|h'
        · contradiction
        · exact .inr e.symm
        exact h'
      · rcases (le_total (finite b) x) with (l|e)|h'
        · contradiction
        · exact .inr e.symm
        exact h'

end ExtendedReal

end Ecma262.ValueDomain
