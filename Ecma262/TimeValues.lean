module

public import Ecma262.TimeValues.Calendar
public import Ecma262.TimeValues.Representation
public import Ecma262.Runtime.DateMethods

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Date
open Number

set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- YearFromTime uses DayFromYear internally. This is its advertised
maximality property with the actual Number-valued TimeFromYear, for
all integer years, including those that round to infinities. -/
theorem largest_time_year (t : Time) :
    (ofInt t.val).lessThan (timeFromYear (yearFromTime t)) = some false ∧
    ∀ y, (ofInt t.val).lessThan (timeFromYear y) = some false → y ≤ yearFromTime t := by
  obtain ⟨first,largest⟩ := largest_year t
  simp only [timeFromYear,time_less_integer,Option.some.injEq,decide_eq_false_iff_not]
  unfold day at *
  exact ⟨by omega,fun y le => largest _ (by omega)⟩

/-- TimeFromYear converts an integer, without clipping. Its declared
output domain only holds for years whose January first is supported.
This differs from the set of years *intersecting* the time range. -/
theorem timeFromYear_domain (y : Int) :
    isTimeValue (timeFromYear y) ↔ -271820 ≤ y ∧ y ≤ 275760 := by
  rw [timeFromYear,integer_time_iff]
  unfold dayFromYear
  omega

/-- Day 0 starts at +0 and is the Thursday at the beginning of
1 January 1970. Neither a leap second nor a negative zero is inserted. -/
def epoch : Time := midnight 0 (by decide)

theorem epoch_fields :
    timeNumber (some epoch) = zero ∧ yearFromTime epoch = 1970 ∧ monthFromTime epoch = 0 ∧
      dateFromTime epoch = 1 ∧ weekDay epoch = 4 ∧ timeWithinDay epoch = 0 := by
  have eq := (calendar_iff epoch 1970 0 1 (by decide)).mp (by decide)
  exact ⟨by decide,eq.1,eq.2.1,eq.2.2,rfl,rfl⟩

/-- The floating-point additions occur in the specified left-to-right
order. Each intermediate value is an exactly representable integer. -/
theorem makeTime_clock (t : Time) :
    makeTime (ofInt (hourFromTime t)) (ofInt (minuteFromTime t))
      (ofInt (secondFromTime t)) (ofInt (millisecondFromTime t)) =
    ofInt (timeWithinDay t) := by
  have bounds := clock_bounds t
  have h := Exact.finite_int (hourFromTime t) (by omega)
  have m := Exact.finite_int (minuteFromTime t) (by omega)
  have s := Exact.finite_int (secondFromTime t) (by omega)
  have ms := Exact.finite_int (millisecondFromTime t) (by omega)
  simp only [makeTime,h.1,m.1,s.1,ms.1,h.2.2,m.2.2,s.2.2,ms.2.2,Bool.and_self,ite_true]
  rw [Exact.multiply _ _ (by omega) (by decide) (by decide),
      Exact.multiply _ _ (by omega) (by decide) (by decide),
      Exact.multiply _ _ (by omega) (by decide) (by decide),
      Exact.add _ _ (by omega) (by omega),Exact.add _ _ (by omega) (by omega),
      Exact.add _ _ (by omega) (by omega),split_clock]

theorem makeDate_instant (t : Time) :
    makeDate (ofInt (day t)) (ofInt (timeWithinDay t)) = ofInt t.val := by
  have days := day_bounds t
  have within := within_bounds t
  have d := Exact.finite_int (day t) (by omega)
  have w := Exact.finite_int (timeWithinDay t) (by omega)
  have sum : day t * 86400000 + timeWithinDay t = t.val := by
    rw [Int.mul_comm,split_day]
  have mul := Exact.multiply (day t) 86400000 (by omega) (by decide) (by decide)
  have add := Exact.add (day t * 86400000) (timeWithinDay t) (by omega) (by omega)
  simp only [makeDate,mul,add,sum,d.1,w.1,(time_exact t).1,Bool.and_self,ite_true]

/-- Exact calendar and clock reconstruction for every supported
millisecond. This uses the signed calendar formula for the date part. -/
theorem reconstruct_number (t : Time) :
    timeClip (makeDate (ofInt (civilDay (yearFromTime t) (monthFromTime t) (dateFromTime t)))
      (makeTime (ofInt (hourFromTime t)) (ofInt (minuteFromTime t))
        (ofInt (secondFromTime t)) (ofInt (millisecondFromTime t)))) = ofInt t.val := by
  rw [calendar_roundtrip,makeTime_clock,makeDate_instant,time_fixed]

/-- The first finite instant is 20 April −271821. The first eleven days
of the range have no finite first-of-month witness. The next month
starts exactly on day −99999989. -/
theorem month_threshold (t : Time) :
    (dayFromYear (yearFromTime t) + monthStart (yearFromTime t) (monthFromTime t)).natAbs ≤
        100000000 ↔ -99999989 ≤ day t := by
  have days := day_bounds t
  have date := date_bounds t
  have maxDate := (calendar_months (yearFromTime t) (monthFromTime t)).2.2.1
  have round := calendar_roundtrip t
  unfold civilDay at round
  by_cases april : day t < -99999989
  · have eq := (calendar_iff t (-271821) 3 (day t + 100000020)
      (by change 1 ≤ _ ∧ _ ≤ 30; omega)).mp (by
        change _ = -100000019 + (day t + 100000020) - 1
        omega)
    omega
  by_cases may : day t < -99999970
  · have eq := (calendar_iff t (-271821) 4 (day t + 99999990)
      (by change 1 ≤ _ ∧ _ ≤ 31; omega)).mp (by
        change _ = -99999989 + (day t + 99999990) - 1
        omega)
    omega
  omega

private def fromFirst (first : Int) (date : Int) : Id Number :=
  if first.natAbs > 100000000 then pure nan
  else pure (((ofInt first).add (ofInt date)).subtract one)

private def fromBalance (y : Number) (month date : Int) : Id Number :=
  if !y.isFinite then pure nan
  else
    let first := dayFromYear y.intForBits + monthStart y.intForBits
      ⟨(month%12).toNat,by omega⟩
    fromFirst first date

private theorem makeDay_finite (y m d : Number)
    (hy : y.isFinite = true) (hm : m.isFinite = true) (hd : d.isFinite = true) :
    makeDay y m d = Id.run (fromBalance
      ((ofInt y.intForBits).add (ofInt (m.intForBits/12))) m.intForBits d.intForBits) := by
  have guard : (!(y.isFinite && m.isFinite && d.isFinite)) ≠ true := by simp [hy,hm,hd]
  unfold makeDay
  rw [ite_eq_right guard]
  rfl

theorem run_pure (x : Number) : Id.run (pure x) = x := rfl

private theorem fromFirst_exact (first date : Int) (dBound : date.natAbs ≤ 31) :
    Id.run (fromFirst first date) =
      if first.natAbs > 100000000 then nan else ofInt (first + date - 1) := by
  unfold fromFirst
  split
  · rfl
  · have plus := Exact.add first date (by omega) (by omega)
    have minus := Exact.minus_one (first + date) (by omega)
    exact Eq.trans (run_pure _) ((congrArg (fun x => x.subtract one) plus).trans minus)

theorem makeDay_normal (year : Int) (month : Fin 12) (date : Int)
    (yBound : year.natAbs ≤ 2^53) (dBound : date.natAbs ≤ 31) :
    makeDay (ofInt year) (ofInt month.val) (ofInt date) =
      if (dayFromYear year + monthStart year month).natAbs > 100000000 then nan
      else ofInt (civilDay year month date) := by
  have y := Exact.finite_int year yBound
  have m := Exact.finite_int month.val (by omega)
  have d := Exact.finite_int date (by omega)
  have balance : (month.val : Int) / 12 = 0 := by omega
  have balanced : (⟨((month.val : Int) % 12).toNat,by omega⟩ : Fin 12) =
      month := Fin.ext (by simp only; omega)
  have addYear := Exact.add year 0 yBound (by decide)
  have step := makeDay_finite _ _ _ y.1 m.1 d.1
  simp only [y.2.2,m.2.2,d.2.2,balance,addYear,Int.add_zero] at step
  rw [step]
  simp only [fromBalance,y.1,y.2.2,Bool.not_true,Bool.false_eq_true,ite_false,balanced,
    fromFirst_exact _ _ dBound,civilDay]

theorem makeDay_calendar (t : Time) :
    makeDay (ofInt (yearFromTime t)) (ofInt (monthFromTime t).val) (ofInt (dateFromTime t)) =
    if day t < -99999989 then nan else ofInt (day t) := by
  have years := year_bounds t
  have date := date_bounds t
  have maxDate := (calendar_months (yearFromTime t) (monthFromTime t)).2.2.1
  have threshold := month_threshold t
  have hm := makeDay_normal (yearFromTime t) (monthFromTime t) (dateFromTime t) (by omega) (by omega)
  simp only [hm,calendar_roundtrip]
  split <;> split
  · rfl
  · exfalso; omega
  · exfalso; omega
  · rfl

end Ecma262.Date

namespace Ecma262.Date
open Number Ecma262.Runtime

/-- Literal MakeDay/MakeTime/MakeDate composition. A date reached by
clipping milliseconds can have an unavailable first-of-month witness.
This is why the unconditional inverse above uses civilDay. -/
theorem constructor_roundtrip (t : Time) :
    makeDate
      (makeDay (ofInt (yearFromTime t)) (ofInt (monthFromTime t).val) (ofInt (dateFromTime t)))
      (makeTime (ofInt (hourFromTime t)) (ofInt (minuteFromTime t))
        (ofInt (secondFromTime t)) (ofInt (millisecondFromTime t))) =
    if day t < -99999989 then nan else ofInt t.val := by
  rw [makeDay_calendar,makeTime_clock]
  split
  · rfl
  · exact makeDate_instant t

/-- The decoder used by the UTC accessors and setters is a left inverse
of the exact encoding, including invalid dates. -/
theorem runtime_decode (t : Option Time) : DateFn.timeValue (timeNumber t) = t := by
  cases t with
  | none => rfl
  | some t =>
    have valid := time_exact t
    unfold DateFn.timeValue
    simp only [timeNumber,valid.2.1,valid.2.2,ite_true,dite_eq_left t.property]

theorem runtime_clip (n : Number) :
    DateFn.timeValue (timeClip n) = clipInstant n := by
  rw [clip_eq,runtime_decode]

theorem runtime_reencode {n : Number} (valid : isTimeValue n) :
    timeNumber (DateFn.timeValue n) = n := by
  obtain ⟨t,rfl⟩ := (timeValue_iff n).mp valid
  rw [runtime_decode]

theorem runtime_utc (δ : Dispatch) (h : Heap) (t : Time) (field : DateFn.Parts → Int) :
    Runs δ h (DateFn.getUTC (ofInt t.val) field) h
      (.ok (.number (ofInt (field (DateFn.parts t))))) := by
  have repr : (ofInt t.val).isNaN = false := by
    obtain ⟨m,eq,_⟩ := Exact.integer t.val (by have := t.property; omega)
    rw [eq]; rfl
  have decoded : DateFn.timeValue (ofInt t.val) = some t := runtime_decode (some t)
  simp only [DateFn.getUTC,repr,Bool.false_eq_true,ite_false,decoded]
  exact .step .resolve .done

/-- Combined Number-domain characterization for §Time Values and Time
Range. Every instant is represented exactly once, clipping is a
retraction, and each instant has a greatest preceding midnight. -/
theorem time_values_and_range :
    (∀ n, isTimeValue n ↔ ∃ t : Option Time, timeNumber t = n) ∧
    (∀ a b, timeNumber a = timeNumber b → a = b) ∧
    (∀ n, isTimeValue (timeClip n) ∧ (timeClip n = n ↔ isTimeValue n)) ∧
    (∀ d, (∃ t : Time, day t = d) ↔ -100000000 ≤ d ∧ d ≤ 100000000) ∧
    (∀ t : Time, let s := midnight (day t) (day_bounds t)
                 s.val ≤ t.val ∧ t.val - s.val = timeWithinDay t ∧
                 ∀ u : Time, timeWithinDay u = 0 → u.val ≤ t.val → u.val ≤ s.val) ∧
    timeNumber (some epoch) = zero ∧ yearFromTime epoch = 1970 ∧ monthFromTime epoch = 0 ∧
      dateFromTime epoch = 1 ∧ weekDay epoch = 4 ∧ timeWithinDay epoch = 0 :=
  ⟨timeValue_iff,fun _ _ => timeNumber_injective,fun n => ⟨timeClip_valid n,timeClip_fixed_iff n⟩,
    available_day,previous_midnight,epoch_fields⟩

end Ecma262.Date
