module

public import Ecma262.ValueDomain.DateAudit.Epoch

@[expose] public section

namespace Ecma262.ValueDomain.DateAudit
open TimeZone
set_option exponentiation.threshold 2200

/-- Reduction by signed Gregorian cycles works before the epoch, too. -/
theorem cycles (y k : Int) :
    Date.dayFromYear (y+400*k) = Date.dayFromYear y + 146097*k ∧
    Date.isLeapYear (y+400*k) = Date.isLeapYear y := by
  unfold Date.dayFromYear Date.isLeapYear
  simp only [decide_eq_decide]
  omega

def representative (ms : Int) : Date.Time :=
  Date.midnight (day ms % 146097) (by omega)

theorem unbounded_year_cycle (ms : Int) :
    yearFromTime ms = Date.yearFromTime (representative ms) + 400*(day ms / 146097) := by
  let t := representative ms
  let k := day ms / 146097
  let y := Date.yearFromTime t
  have eq : Date.day t = day ms % 146097 := Date.day_midnight ..
  have a : Date.dayFromYear y ≤ Date.day t ∧ Date.day t < Date.dayFromYear (y+1) :=
    (Date.yearWitness t).property
  have b : Date.dayFromYear (yearFromTime ms) ≤ day ms ∧
      day ms < Date.dayFromYear (yearFromTime ms+1) := (yearWitness ms).property
  have step : day ms = Date.day t + 146097*k := by unfold k;omega
  have c : Date.dayFromYear (y+400*k) ≤ day ms := by rw [(cycles ..).1];omega
  have d : day ms < Date.dayFromYear (y+400*k+1) := by
    rw [show y+400*k+1 = y+1+400*k by omega,(cycles ..).1]
    omega
  change yearFromTime ms = y+400*k
  rcases Int.lt_trichotomy (yearFromTime ms) (y+400*k) with lt|e|gt
  · by_cases h : yearFromTime ms+1 = y+400*k
    · rw [← h] at c;omega
    have := Date.year_lt (show yearFromTime ms+1 < y+400*k by omega);omega
  · exact e
  by_cases h : y+400*k+1 = yearFromTime ms
  · rw [h] at d;omega
  have := Date.year_lt (show y+400*k+1 < yearFromTime ms by omega);omega

theorem unbounded_ordinal (ms : Int) :
    dayWithinYear ms = Date.dayWithinYear (representative ms) := by
  unfold dayWithinYear Date.dayWithinYear
  rw [unbounded_year_cycle,(cycles ..).1]
  have eq : Date.day (representative ms) = day ms % 146097 := Date.day_midnight ..
  omega

theorem unbounded_month (ms : Int) :
    monthFromTime ms = Date.monthFromTime (representative ms) := by
  unfold monthFromTime Date.monthFromTime
  rw [unbounded_year_cycle,(cycles ..).2,unbounded_ordinal]

theorem unbounded_date (ms : Int) : dateFromTime ms = Date.dateFromTime (representative ms) := by
  unfold dateFromTime Date.dateFromTime Date.monthStart
  rw [unbounded_year_cycle,(cycles ..).2,unbounded_ordinal,unbounded_month]

theorem unbounded_date_bounds (ms : Int) : 1 ≤ dateFromTime ms ∧ dateFromTime ms ≤ 31 := by
  rw [unbounded_date]
  have h := Date.date_bounds (representative ms)
  exact ⟨h.1,Int.le_trans h.2 (Date.calendar_months _ _).2.2.1⟩

/-- The nine argument fields of GetNamedTimeZoneEpochNanoseconds in
UTC. No assumption that the wall reading itself is in epoch range. -/
def fields (ms : Int) : ISODateTime :=
  ⟨yearFromTime ms,⟨(monthFromTime ms).val+1,by omega⟩,
   ⟨dateFromTime ms,unbounded_date_bounds ms⟩,
   ⟨(hourFromTime ms).toNat,by unfold hourFromTime;omega⟩,
   ⟨(minuteFromTime ms).toNat,by unfold minuteFromTime;omega⟩,
   ⟨(secondFromTime ms).toNat,by unfold secondFromTime;omega⟩,
   ⟨(millisecondFromTime ms).toNat,by unfold millisecondFromTime;omega⟩,0,0⟩

theorem wall_day (ms : Int) : wallDay (fields ms) = day ms := by
  have m : month (fields ms) = monthFromTime ms := by
    apply Fin.ext
    simp [fields,month]
  rw [wallDay,firstDay,m]
  simp only [fields,dateFromTime,dayWithinYear]
  omega

theorem wall_exact (ms : Int) : (fields ms).wall = ms * nanosecondsPerMillisecond := by
  have e : wallMilliseconds (fields ms) = ms := by
    rw [wallMilliseconds,wall_day]
    simp only [clock,fields,day,hourFromTime,minuteFromTime,secondFromTime,millisecondFromTime]
    omega
  rw [wall_decomposition,e]
  simp [fields]

theorem possible_fields (z : Zone) (t : Number) (whole : t.isIntegral) :
    z.possible (wallNanoseconds t) =
      getNamedTimeZoneEpochNanoseconds z (fields t.intForBits) := by
  rw [wall_of_integral _ whole,← wall_exact,z.possible_named]

/-- An actual earlier integral Number with a nonempty bounded named
lookup, as required by the quantified tBefore step. -/
def Earlier (z : Zone) (t : Number) (w : Int) :=
  (∃ n : Number, mathematical (.number n) = some (Real.ofInt w) ∧ n.lessThan t = some true) ∧
  getNamedTimeZoneEpochNanoseconds z (fields w) ≠ []

theorem tick_value {n : Number} {w : Int} :
    mathematical (.number n) = some (Real.ofInt w) ↔
    n.isFinite ∧ instantTicks n = w*Number.scale := by
  cases n <;> simp [mathematical,Number.isFinite,instantTicks,Real.ofInt,Real.ofTicks_inj]

theorem earlier_iff {z : Zone} {t : Number} (f : t.isFinite) (w : Int) :
    Earlier z t w ↔ Prior z t w := by
  have comp {n : Number} (p : n.isFinite) :
      n.lessThan t = some true ↔ instantTicks n < instantTicks t := by
    cases t <;> cases n <;> first | contradiction | simp [Number.lessThan,instantTicks]
  have canonical {n : Number} (h : mathematical (.number n) = some (Real.ofInt w)) :
      integralMillisecond w := by
    change (Number.ofInt w).isFinite ∧ _
    rw [← tick_value]
    by_cases zero : n = .negZero
    · subst n
      have e := Real.ofInt_inj.mp (Option.some.inj (h.symm.trans (signed_zero true)))
      subst w
      exact signed_zero false
    have i := (integral_iff n).mpr ⟨w,h⟩
    have e := Real.ofInt_inj.mp (Option.some.inj (h.symm.trans (integral_value _ i)))
    rw [e,Date.integral_roundtrip i zero]
    exact integral_value _ i
  unfold Earlier Prior
  rw [← Zone.possible_named,wall_exact]
  constructor
  · rintro ⟨⟨n,h,lt⟩,a⟩
    have ⟨p,e⟩ := tick_value.mp h
    rw [comp p,e] at lt
    exact ⟨canonical h,lt,a⟩
  rintro ⟨h,b,a⟩
  exact ⟨⟨_,tick_value.mpr h,(comp h.1).mpr (by rwa [h.2])⟩,a⟩

def Matches (z : Zone) (t : Number) :=
  getNamedTimeZoneEpochNanoseconds z (fields t.intForBits)

/-- First possible instant, or last instant at the largest admissible
earlier reading if the original lookup has no possible instant. -/
def Selection (z : Zone) (t : Number) (i : EpochNanoseconds) : Prop :=
  (∃ rest, Matches z t = i :: rest) ∨
  (Matches z t = [] ∧ ∃ w, Earlier z t w ∧ (∀ v, Earlier z t v → v ≤ w) ∧
    ∃ front, getNamedTimeZoneEpochNanoseconds z (fields w) = front ++ [i])

theorem selection_unique {z t i j} (u : Selection z t i) (v : Selection z t j) : i = j := by
  rcases u with ⟨_,h⟩|⟨h,a,x,b,s,e⟩ <;> rcases v with ⟨_,g⟩|⟨g,d,y,c,p,q⟩
  · exact (List.cons.inj (h.symm.trans g)).1
  · rw [h] at g; contradiction
  · rw [g] at h; contradiction
  have eq := Int.le_antisymm (c _ x) (b _ y)
  subst d
  have := congrArg List.getLast? (e.symm.trans q)
  simpa using this

theorem selected {z : Rules} {t : Number} (f : t.isFinite) (h : t.isIntegral)
    {i : EpochNanoseconds} (e : disambiguatedInstant? z t f = some i) : Selection z.toZone t i := by
  have eq : z.possible (wallNanoseconds t) = Matches z.toZone t := possible_fields _ _ h
  cases p : z.possible (wallNanoseconds t) with
  | cons j rest =>
    rw [disambiguate_first _ _ _ p] at e
    cases e
    exact .inl ⟨rest,(eq.symm.trans p)⟩
  | nil =>
    rw [disambiguate_gap _ _ _ p] at e
    cases a : z.before t f p with
    | absent => rw [a] at e;contradiction
    | found w ok best =>
      rw [a,priorInstant?] at e
      cases e
      refine .inr ⟨(eq.symm.trans p),w,(earlier_iff f w).mpr ok,fun v d => best v ((earlier_iff f v).mp d),?_⟩
      rw [← Zone.possible_named,wall_exact]
      exact ⟨_,(List.dropLast_concat_getLast ok.2.2).symm⟩

theorem selection_iff {z : Rules} {t : Number} (f : t.isFinite) (h : t.isIntegral)
    (i : EpochNanoseconds) : disambiguatedInstant? z t f = some i ↔ Selection z.toZone t i := by
  refine ⟨selected f h,fun u => ?_⟩
  cases p : disambiguatedInstant? z t f with
  | some j => exact congrArg some (selection_unique (selected f h p) u)
  | none =>
    obtain ⟨e,g⟩ := (disambiguate_none z t f).mp p
    rcases u with ⟨_,eq⟩|⟨_,w,a,_⟩
    · rw [possible_fields _ _ h] at e
      unfold Matches at eq
      rw [e] at eq;contradiction
    exact False.elim (g _ ((earlier_iff f w).mp a))

theorem named_utc_iff {sys : System} {t v : Number} (f : t.isFinite) (h : t.isIntegral)
    (named : parseTimeZoneOffsetString (systemTimeZoneIdentifier sys) = none) :
    let z := sys.database.rules (systemTimeZoneIdentifier sys)
    utc? sys t = some v ↔ ∃ i, Selection z.toZone t i ∧
      t.subtract (.ofInt (offsetMilliseconds (getNamedTimeZoneOffsetNanoseconds z.toZone i))) = v := by
  rw [utc_named sys t f named]
  simp only [h,ite_true,Option.map_eq_some_iff,selection_iff f h,getNamedTimeZoneOffsetNanoseconds]

end Ecma262.ValueDomain.DateAudit
