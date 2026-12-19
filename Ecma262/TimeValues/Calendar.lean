module

public import Ecma262.Date

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Date

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The first instant of day `d`. The domain includes both endpoints,
so day +100000000 contains just its initial millisecond. -/
def midnight (d : Int) (range : -100000000 ≤ d ∧ d ≤ 100000000) : Time :=
  ⟨86400000 * d,by omega⟩

theorem day_bounds (t : Time) : -100000000 ≤ day t ∧ day t ≤ 100000000 := by
  have := t.property
  unfold day
  omega

theorem within_bounds (t : Time) : 0 ≤ timeWithinDay t ∧ timeWithinDay t < 86400000 := by
  unfold timeWithinDay
  omega

theorem day_midnight (d : Int) (range) : day (midnight d range) = d := by
  unfold day midnight
  simp only
  omega

theorem midnight_iff (t : Time) :
    timeWithinDay t = 0 ↔ ∃ d, t.val = 86400000 * d := by
  constructor
  · intro zero
    exact ⟨day t,by simpa [zero] using (split_day t).symm⟩
  · rintro ⟨d,x⟩
    unfold timeWithinDay
    omega

/-- The day selected by floor division is the greatest available UTC
midnight at or before the instant, even before the epoch. -/
theorem previous_midnight (t : Time) :
    let s := midnight (day t) (day_bounds t)
    s.val ≤ t.val ∧ t.val - s.val = timeWithinDay t ∧
    ∀ u : Time, timeWithinDay u = 0 → u.val ≤ t.val → u.val ≤ s.val := by
  dsimp only [midnight]
  have := split_day t
  have := within_bounds t
  refine ⟨by omega,by omega,?_⟩
  intro u start earlier
  obtain ⟨d,eq⟩ := (midnight_iff u).mp start
  omega

theorem available_day (d : Int) :
    (∃ t : Time, day t = d) ↔ -100000000 ≤ d ∧ d ≤ 100000000 := by
  constructor
  · rintro ⟨t,rfl⟩
    exact day_bounds t
  · exact fun h => ⟨_,day_midnight d h⟩

theorem only_final_midnight (t : Time) :
    day t = 100000000 ↔ t.val = 8640000000000000 := by
  have := t.property
  unfold day
  omega

theorem clock_bounds (t : Time) :
    (0 ≤ hourFromTime t ∧ hourFromTime t < 24) ∧
    (0 ≤ minuteFromTime t ∧ minuteFromTime t < 60) ∧
    (0 ≤ secondFromTime t ∧ secondFromTime t < 60) ∧
    (0 ≤ millisecondFromTime t ∧ millisecondFromTime t < 1000) := by
  unfold hourFromTime minuteFromTime secondFromTime millisecondFromTime
  omega

theorem split_clock (t : Time) :
    hourFromTime t * 3600000 + minuteFromTime t * 60000 +
      secondFromTime t * 1000 + millisecondFromTime t = timeWithinDay t := by
  unfold hourFromTime minuteFromTime secondFromTime millisecondFromTime timeWithinDay
  omega

theorem leap_criterion (y : Int) :
    isLeapYear y = true ↔ y % 4 = 0 ∧ (y % 400 = 0 ∨ y % 100 ≠ 0) := by
  simp only [isLeapYear,decide_eq_true_eq]
  omega

/-- Count intercalary days by accumulating the difference between
successive January firsts and the 365-day common year. -/
def leapCount (y : Int) : Nat → Int
  | 0 => 0
  | n+1 => leapCount y n + if isLeapYear (y + n) then 1 else 0

theorem days_between (y : Int) (n : Nat) :
    dayFromYear (y + n) - dayFromYear y = 365 * n + leapCount y n := by
  induction n with
  | zero => simp [leapCount]
  | succ n ih =>
    rw [leapCount,Int.natCast_succ,← Int.add_assoc]
    have := year_length (y+n)
    cases h : isLeapYear (y+n) <;> simp [h] at this ⊢ <;> omega

theorem leaps_per_cycle (y : Int) : leapCount y 400 = 97 := by
  have h : dayFromYear (y+400) - dayFromYear y = 365 * 400 + leapCount y 400 :=
    days_between y 400
  rw [four_centuries] at h
  omega

def monthLength (y : Int) (m : Fin 12) : Int :=
  #[31,28,31,30,31,30,31,31,30,31,30,31][m.val]'(m.isLt) +
    (if isLeapYear y && m.val == 1 then 1 else 0)

/-- Bounds for each calendar month and disjointness of their intervals
within either kind of year. -/
theorem calendar_months (y : Int) :
    ∀ m : Fin 12, 0 ≤ monthStart y m ∧ 28 ≤ monthLength y m ∧ monthLength y m ≤ 31 ∧
      monthStart y m + monthLength y m ≤ (if isLeapYear y then 366 else 365) ∧
      ∀ n : Fin 12, m < n → monthStart y m + monthLength y m ≤ monthStart y n := by
  unfold monthStart monthLength
  generalize isLeapYear y = leap
  cases leap <;> decide +kernel

theorem date_bounds (t : Time) :
    1 ≤ dateFromTime t ∧ dateFromTime t ≤ monthLength (yearFromTime t) (monthFromTime t) := by
  have range := ordinal_bounds t
  unfold dateFromTime
  generalize eq : monthFromTime t = m
  unfold monthFromTime at eq
  unfold monthStart monthLength
  generalize dayWithinYear t = d at *
  generalize isLeapYear (yearFromTime t) = leap at *
  cases leap <;> simp only [Bool.false_eq_true,ite_false,ite_true] at *
  all_goals repeat' split at eq
  all_goals subst m
  all_goals simp +decide [
    show (3 : Fin 12).val = 3 from rfl,
    show (4 : Fin 12).val = 4 from rfl,
    show (5 : Fin 12).val = 5 from rfl,
    show (6 : Fin 12).val = 6 from rfl,
    show (7 : Fin 12).val = 7 from rfl,
    show (8 : Fin 12).val = 8 from rfl,
    show (9 : Fin 12).val = 9 from rfl,
    show (10 : Fin 12).val = 10 from rfl,
    show (11 : Fin 12).val = 11 from rfl]
  all_goals omega

theorem year_bounds (t : Time) : -271821 ≤ yearFromTime t ∧ yearFromTime t ≤ 275760 := year_range t

private theorem identifies_year {t : Time}
    (lower : dayFromYear y ≤ day t) (upper : day t < dayFromYear (y+1)) :
    yearFromTime t = y := by
  obtain ⟨starts,largest⟩ := largest_year t
  have := largest _ lower
  by_cases gt : y+1 < yearFromTime t
  · have := year_lt gt; omega
  by_cases eq : y+1 = yearFromTime t
  · rw [eq] at upper; omega
  omega

private theorem month_unique {y : Int} {m n : Fin 12} {d : Int}
    (a : monthStart y m ≤ d ∧ d < monthStart y m + monthLength y m)
    (b : monthStart y n ≤ d ∧ d < monthStart y n + monthLength y n) : m = n := by
  by_cases less : m < n
  · have := (calendar_months y m).2.2.2.2 n less; omega
  by_cases more : n < m
  · have := (calendar_months y n).2.2.2.2 m more; omega
  omega

/-- The signed, zero-based Gregorian day index of a civil date.
In contrast to MakeDay this formula also applies when the first of
the month is outside the finite time-value range. -/
def civilDay (y : Int) (m : Fin 12) (d : Int) : Int :=
  dayFromYear y + monthStart y m + d - 1

theorem calendar_roundtrip (t : Time) :
    civilDay (yearFromTime t) (monthFromTime t) (dateFromTime t) = day t := by
  unfold civilDay dateFromTime dayWithinYear
  omega

theorem calendar_iff (t : Time) (y : Int) (m : Fin 12) (d : Int)
    (valid : 1 ≤ d ∧ d ≤ monthLength y m) :
    day t = civilDay y m d ↔ yearFromTime t = y ∧ monthFromTime t = m ∧ dateFromTime t = d := by
  constructor
  · intro eq
    obtain ⟨start,_,_,stop,_⟩ := calendar_months y m
    unfold civilDay at eq
    have sy := year_length y
    have yEq : yearFromTime t = y := identifies_year (by omega) (by omega)
    subst y
    have ord := date_bounds t
    unfold dateFromTime dayWithinYear at ord
    have mEq : monthFromTime t = m := month_unique (y := yearFromTime t)
      (d := day t - dayFromYear (yearFromTime t)) (by omega) (by omega)
    subst m
    exact ⟨rfl,rfl,by unfold dateFromTime dayWithinYear; omega⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact (calendar_roundtrip t).symm

/-- Precisely the implementation's range test on the first day of the
balanced month, expressed as the existence query made by MakeDay. -/
theorem first_available (y : Int) (m : Fin 12) :
    (dayFromYear y + monthStart y m).natAbs ≤ 100000000 ↔
      ∃ t : Time, yearFromTime t = y ∧ monthFromTime t = m ∧ dateFromTime t = 1 := by
  have enough := (calendar_months y m).2.1
  have eq (t : Time) := calendar_iff t y m 1 (by omega)
  simp only [← eq,available_day,civilDay]
  omega

/-- Exact characterization in both directions, including divisibility
and floor division before 1970. There is no second numbered 60. -/
theorem instant_iff (t : Time) (y : Int) (m : Fin 12) (d : Int)
    (h : Fin 24) (min sec : Fin 60) (ms : Fin 1000) (valid : 1 ≤ d ∧ d ≤ monthLength y m) :
    t.val = 86400000 * civilDay y m d + (h.val * 3600000 + (min.val : Int) * 60000 +
      (sec.val : Int) * 1000 + ms.val) ↔
    yearFromTime t = y ∧ monthFromTime t = m ∧ dateFromTime t = d ∧
      hourFromTime t = h.val ∧ minuteFromTime t = min.val ∧
      secondFromTime t = sec.val ∧ millisecondFromTime t = ms.val := by
  have split := split_day t
  have within := within_bounds t
  have clock := split_clock t
  have bounds := clock_bounds t
  constructor
  · intro eq
    obtain ⟨yy,mm,dd⟩ := (calendar_iff t y m d valid).mp (by omega)
    exact ⟨yy,mm,dd,by omega⟩
  · rintro ⟨yy,mm,dd,rest⟩
    have := (calendar_iff t y m d valid).mpr ⟨yy,mm,dd⟩
    omega

theorem reconstruct (t : Time) :
    86400000 * civilDay (yearFromTime t) (monthFromTime t) (dateFromTime t) +
      (hourFromTime t * 3600000 + minuteFromTime t * 60000 + secondFromTime t * 1000 +
        millisecondFromTime t) = t.val := by
  rw [calendar_roundtrip,split_clock,split_day]

end Ecma262.Date
