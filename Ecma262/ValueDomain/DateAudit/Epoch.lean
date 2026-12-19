module

public import Ecma262.ValueDomain.DateAudit.MakeDay

@[expose] public section

namespace Ecma262.ValueDomain.DateAudit
open TimeZone
open Date (makeTime makeDay makeDate dayFromYear monthStart civilDay)
set_option exponentiation.threshold 2200

def month (f : ISODateTime) : Fin 12 :=
  ⟨(f.month.val-1).toNat,by have := f.month.property;omega⟩

def firstDay (f : ISODateTime) : Int := dayFromYear f.year + monthStart f.year (month f)
def wallDay (f : ISODateTime) : Int := firstDay f + f.day.val - 1

def clock (f : ISODateTime) : Int :=
  f.hour.val * (3600000:Int) + f.minute.val * (60000:Int) +
    f.second.val * (1000:Int) + f.millisecond.val

def wallMilliseconds (f : ISODateTime) := wallDay f * 86400000 + clock f

theorem clock_range (f : ISODateTime) : 0 ≤ clock f ∧ clock f < 86400000 := by
  unfold clock
  omega

theorem wall_decomposition (f : ISODateTime) :
    f.wall = wallMilliseconds f * nanosecondsPerMillisecond +
      f.microsecond.val * nanosecondsPerMicrosecond + f.nanosecond.val := by
  unfold ISODateTime.wall wallMilliseconds wallDay firstDay clock month
  dsimp only
  rw [show nanosecondsPerDay = 86400000000000 by decide,
    show nanosecondsPerSecond = 1000000000 by decide,
    show nanosecondsPerMillisecond = 1000000 by decide]
  omega

theorem makeTime_iso (f : ISODateTime) :
    makeTime (.ofInt f.hour.val) (.ofInt f.minute.val) (.ofInt f.second.val)
      (.ofInt f.millisecond.val) = .ofInt (clock f) := by
  obtain ⟨h,_,eh⟩ := Date.Exact.finite_int f.hour.val (by omega)
  obtain ⟨m,_,em⟩ := Date.Exact.finite_int f.minute.val (by omega)
  obtain ⟨s,_,es⟩ := Date.Exact.finite_int f.second.val (by omega)
  obtain ⟨u,_,eu⟩ := Date.Exact.finite_int f.millisecond.val (by omega)
  simp only [makeTime,h,m,s,u,eh,em,es,eu,Bool.and_self,ite_true]
  rw [Date.Exact.multiply _ _ (by omega) (by decide) (by decide),
    Date.Exact.multiply _ _ (by omega) (by decide) (by decide),
    Date.Exact.multiply _ _ (by omega) (by decide) (by decide),
    Date.Exact.add _ _ (by omega) (by omega),Date.Exact.add _ _ (by omega) (by omega),
    Date.Exact.add _ _ (by omega) (by omega)]
  rfl

theorem makeDay_iso (f : ISODateTime) :
    makeDay (.ofInt f.year) (.ofInt (f.month.val-1)) (.ofInt f.day.val) =
      if (firstDay f).natAbs > 100000000 then .nan else .ofInt (wallDay f) := by
  have m := f.month.property
  have d := f.day.property
  rw [show f.month.val-1 = ((month f).val : Int) by unfold month; dsimp;omega]
  exact unbounded_year f.year (month f) f.day.val (by omega)

theorem wall_bounds {f : ISODateTime} (h : (firstDay f).natAbs ≤ 100000000) :
    (wallDay f).natAbs ≤ 100000030 ∧ (wallMilliseconds f).natAbs ≤ 2^53 := by
  have d := f.day.property
  have c := clock_range f
  unfold wallMilliseconds wallDay
  omega

theorem makeDate_iso {f : ISODateTime} (h : (firstDay f).natAbs ≤ 100000000) :
    makeDate (.ofInt (wallDay f)) (.ofInt (clock f)) = .ofInt (wallMilliseconds f) := by
  have ⟨day,ms⟩ := wall_bounds h
  have ck := clock_range f
  have a := (Date.Exact.finite_int (wallDay f) (by omega)).1
  have b := (Date.Exact.finite_int (clock f) (by omega)).1
  have c := (Date.Exact.finite_int _ ms).1
  unfold wallMilliseconds at c ⊢
  simp only [makeDate,a,b,Date.Exact.multiply (wallDay f) 86400000 (by omega)
    (by decide) (by decide),Date.Exact.add (wallDay f * 86400000) (clock f) (by omega) (by omega),c,Bool.and_self,ite_true]

def epochResult (ms : Number) (f : ISODateTime) : Option EpochNanoseconds :=
  if ms.isIntegral then epochCount? (ms.intForBits * nanosecondsPerMillisecond +
    f.microsecond.val * nanosecondsPerMicrosecond + f.nanosecond.val)
  else none

theorem epoch_reduce (f : ISODateTime) :
    getUTCEpochNanoseconds f = epochResult
      (makeDate (if (firstDay f).natAbs > 100000000 then .nan else .ofInt (wallDay f))
        (.ofInt (clock f))) f := by
  unfold getUTCEpochNanoseconds
  simp only [makeDay_iso,makeTime_iso]
  rfl

/-- Exact result and exact domain of GetUTCEpochNanoseconds for every
input of its declared type, including arbitrarily large positive and
negative years and day-of-month values that normalize into a new month.
The first-of-month requirement precedes the final nanosecond check. -/
theorem getUTC (f : ISODateTime) :
    getUTCEpochNanoseconds f =
      if (firstDay f).natAbs > 100000000 then none else epochCount? f.wall := by
  rw [epoch_reduce]
  split
  · rfl
  next h =>
    have a := Nat.le_of_not_lt h
    obtain ⟨_,g,e⟩ := Date.Exact.finite_int _ (wall_bounds a).2
    rw [makeDate_iso a,epochResult,ite_eq_left g,e,wall_decomposition]

theorem getUTC_iff (f : ISODateTime) (i : EpochNanoseconds) :
    getUTCEpochNanoseconds f = some i ↔
      (∃ t : Date.Time, Date.yearFromTime t = f.year ∧ Date.monthFromTime t = month f ∧
        Date.dateFromTime t = 1) ∧ i.val = f.wall := by
  rw [getUTC,← Date.first_available]
  unfold firstDay epochCount?
  split
  next h => simp [Nat.not_le_of_lt h]
  next h =>
    simp only [Nat.le_of_not_lt h,true_and]
    split
    · simp [Subtype.ext_iff,eq_comm]
    next g =>
      exact iff_of_false (by intro e;contradiction) (fun e => g (e ▸ i.property))

theorem default_named (f : ISODateTime) :
    defaultNamedTimeZoneEpochNanoseconds f = some
      (getNamedTimeZoneEpochNanoseconds (fixedRules 0).toZone f) ↔
    (firstDay f).natAbs ≤ 100000000 ∧
      minEpochNanoseconds ≤ f.wall ∧ f.wall ≤ maxEpochNanoseconds := by
  rw [defaultNamedTimeZoneEpochNanoseconds,getUTC]
  simp only [getNamedTimeZoneEpochNanoseconds,Zone.possible,fixedRules,fixedZone,Int.sub_zero,
    List.filterMap_cons,List.filterMap_nil,epochCount?]
  split <;> split <;> simp_all <;> omega

end Ecma262.ValueDomain.DateAudit
