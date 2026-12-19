module

public import Ecma262.ValueDomain.DateAudit.Operations

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.ValueDomain.DateAudit
open Date
set_option exponentiation.threshold 2200

def balancedYear (y m : Int) := (Number.ofInt y).add (.ofInt (m/12))
def balancedMonth (m : Int) : Fin 12 := ⟨(m%12).toNat,by omega⟩

theorem balance (y m : Int) : 12 * (y + m/12) + (balancedMonth m).val = 12*y + m := by
  unfold balancedMonth
  simp only
  omega

/-- The witness in MakeDay step 8. Year equality uses the exact
mathematical value of the *rounded* sum in step 5. -/
def First (y : Number) (m : Fin 12) (t : Time) :=
  mathematical (.number y) = some (Real.ofInt (yearFromTime t)) ∧
  monthFromTime t = m ∧ dateFromTime t = 1

def offsetDay (day₀ d : Int) :=
  ((Number.ofInt day₀).add (.ofInt d)).subtract .one

def finish (y : Number) (m : Fin 12) (d : Int) : Number :=
  if y.isFinite then
    let day₀ := dayFromYear y.intForBits + monthStart y.intForBits m
    if day₀.natAbs > 100000000 then .nan else offsetDay day₀ d
  else .nan

private theorem run_first (first d : Int) :
    Id.run (if first.natAbs > 100000000 then pure Number.nan else
      pure (((Number.ofInt first).add (.ofInt d)).subtract .one)) =
    if first.natAbs > 100000000 then .nan else offsetDay first d := by
  split <;> exact Ecma262.Date.run_pure _

theorem reduce {a b c : Number} (ha : a.isFinite) (hb : b.isFinite) (hc : c.isFinite) :
    makeDay a b c =
      finish (balancedYear a.intForBits b.intForBits) (balancedMonth b.intForBits) c.intForBits := by
  unfold makeDay
  rw [ite_eq_right (by simp [ha,hb,hc])]
  unfold finish
  generalize g : balancedYear a.intForBits b.intForBits = y
  unfold balancedYear at g
  simp only [g]
  cases f : y.isFinite <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true]
  · exact Ecma262.Date.run_pure _
  exact run_first _ _

theorem first_iff {y : Number} (h : y.isIntegral) (m : Fin 12) (t : Time) :
    First y m t ↔ day t = dayFromYear y.intForBits + monthStart y.intForBits m := by
  have e := (calendar_months y.intForBits m).2.1
  rw [First,integral_value _ h,Option.some.injEq,Real.ofInt_inj,eq_comm (a := y.intForBits)]
  simpa only [civilDay,Int.add_sub_cancel] using
    (calendar_iff t y.intForBits m 1 (by omega)).symm

theorem finish_witness {y : Number} {m : Fin 12} {t : Time} (h : y.isIntegral)
    (p : First y m t) (d : Int) : finish y m d = offsetDay (day t) d := by
  have f : y.isFinite := by cases y <;> first | rfl | contradiction
  have eq := (first_iff h m t).mp p
  have range := day_bounds t
  simp only [finish,f,ite_true,← eq]
  rw [ite_eq_right (by omega)]

theorem finish_missing {y : Number} {m : Fin 12}
    (h : y.isFinite → y.isIntegral) (no : ¬ ∃ t, First y m t) (d : Int) :
    finish y m d = .nan := by
  unfold finish
  split
  next f =>
    have outside : (dayFromYear y.intForBits + monthStart y.intForBits m).natAbs > 100000000 := by
      apply Nat.lt_of_not_ge
      intro range
      obtain ⟨t,e⟩ := (first_available ..).mp range
      exact no ⟨t,by simp [First,e,integral_value _ (h f)]⟩
    simp only [outside,ite_true]
  rfl

theorem ofInt_not_nan (d : Int) : Number.ofInt d ≠ .nan := by
  unfold Number.ofInt Number.roundTicks
  dsimp only
  split <;> intro h <;> contradiction

theorem offsetDay_not_nan (t : Time) (d : Int) : offsetDay (day t) d ≠ .nan := by
  have range := day_bounds t
  have finite := (Exact.finite_int (day t) (by omega)).1
  have add (x y : Number) (fx : x.isFinite) (ny : y ≠ .nan) : x.add y ≠ .nan := by
    cases x <;> cases y <;> try contradiction
    · intro e;contradiction
    unfold Number.add Number.roundTicks
    dsimp only
    split <;> intro e <;> contradiction
  have sub (x : Number) (nx : x ≠ .nan) : x.subtract .one ≠ .nan := by
    cases x with
    | nan => contradiction
    | inf => intro h;contradiction
    | finite => exact add _ _ rfl (by decide)
  exact sub _ (add _ _ finite (ofInt_not_nan d))

/-- Complete characterization for arbitrary finite inputs, including
non-integral inputs, negative months, out-of-range intermediate years,
floating-point cancellation, and dates outside the clock range. -/
theorem makeDay_steps {a b c : Number} {x y z : Real}
    (ha : mathematical (.number a) = some x) (hb : mathematical (.number b) = some y)
    (hc : mathematical (.number c) = some z) :
    let first := First (balancedYear x.truncate y.truncate) (balancedMonth y.truncate)
    (makeDay a b c = .nan ↔ ¬∃ t, first t) ∧
    (∀ t, first t → makeDay a b c = offsetDay (day t) z.truncate) := by
  have f (n : Number) {v : Real} (p : mathematical (.number n) = some v) : n.isFinite := by
    cases n <;> first | rfl | contradiction
  rw [reduce (f _ ha) (f _ hb) (f _ hc),intForBits_truncate _ _ ha,
    intForBits_truncate _ _ hb,intForBits_truncate _ _ hc]
  intro first
  have good (t) (p : first t) : (balancedYear x.truncate y.truncate).isIntegral := by
    exact (integral_iff _).mpr ⟨_,p.1⟩
  refine ⟨⟨?_,fun h => finish_missing (rounded_add _ _) h _⟩,
    fun t p => finish_witness (good t p) p _⟩
  rintro eq ⟨t,p⟩
  rw [finish_witness (good t p) p] at eq
  exact offsetDay_not_nan _ _ eq

theorem first_year (y : Int) (m : Fin 12)
    (h : (dayFromYear y + monthStart y m).natAbs ≤ 100000000) :
    -271821 ≤ y ∧ y ≤ 275760 := by
  obtain ⟨t,rfl,_⟩ := (first_available ..).mp h
  exact year_bounds t

theorem year_huge (y : Int) (h : 2^53 < y.natAbs) (m : Fin 12) :
    ¬∃ t, First (Number.ofInt y) m t := by
  rintro ⟨t,e,_⟩
  have hy := year_bounds t
  have lo := Exact.less_integer (-271822) y (by decide)
  have hi := Exact.less_integer 275760 y (by decide)
  have eq : Number.ofInt y = Number.ofInt (yearFromTime t) := by
    have f : (Number.ofInt y).isFinite := by
      generalize ex : Number.ofInt y = x at e ⊢
      cases x <;> first | rfl | cases e
    have a := integral_value _ (integer_round _ f)
    rw [← integral_roundtrip (integer_round _ f) (never_minus_zero y)]
    exact congrArg Number.ofInt (Real.ofInt_inj.mp (Option.some.inj (a.symm.trans e)))
  rw [eq,Exact.less_integer _ _ (by decide)] at lo hi
  simp only [Option.some.injEq,decide_eq_decide] at lo hi
  omega

theorem ofInt_add_zero (y : Int) (f : (Number.ofInt y).isFinite) :
    (Number.ofInt y).add (.ofInt 0) = .ofInt y := by
  have h := integer_round _ f
  have g := integral_roundtrip h (never_minus_zero y)
  generalize e : Number.ofInt y = n at g h f ⊢
  cases n with
  | nan | inf => cases f
  | finite s m =>
    change (Number.finite s m).add (.finite false 0) = _
    have eq := Option.some.inj ((finite_value ..).symm.trans (integral_value _ h))
    have z : finite false 0 = 0 := rfl
    simp only [number_add,Bool.false_eq_true,and_false,false_and,ite_false,z,Real.add_zero,eq,
      Real.toNumber_ofInt,g]

/-- Generalize the bounded MakeDay reconstruction to the unbounded year
domain used by GetUTCEpochNanoseconds. No integer over 2⁵³ in magnitude
can round into a supported calendar year. -/
theorem unbounded_year (y : Int) (m : Fin 12) (d : Int) (hd : d.natAbs ≤ 31) :
    makeDay (.ofInt y) (.ofInt m.val) (.ofInt d) =
      if (dayFromYear y + monthStart y m).natAbs > 100000000 then .nan
      else .ofInt (civilDay y m d) := by
  by_cases h : y.natAbs ≤ 2^53
  · exact makeDay_normal _ _ _ h hd
  have out : (dayFromYear y + monthStart y m).natAbs > 100000000 :=
    Nat.lt_of_not_ge (fun p => by have := first_year _ _ p; omega)
  rw [ite_eq_left out]
  by_cases f : (Number.ofInt y).isFinite
  · obtain ⟨p,_,g⟩ := Exact.finite_int (m.val:Int) (by omega)
    have bound : (m.val:Int) / 12 = 0 := by omega
    rw [reduce f p (Exact.finite_int d (by omega)).1,balancedYear,g,bound,
      integral_roundtrip (integer_round _ f) (never_minus_zero _),ofInt_add_zero _ f]
    exact finish_missing (fun a => integer_round y a) (year_huge y (by omega) _) _
  unfold makeDay
  rw [ite_eq_left (by simp [show (Number.ofInt y).isFinite = false by simpa using f])]
  exact Ecma262.Date.run_pure _

end Ecma262.ValueDomain.DateAudit
