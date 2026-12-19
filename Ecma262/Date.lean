module

public import Ecma262.Number

@[expose] public section

namespace Ecma262.Date
abbrev Time := { ms : Int // -8640000000000000 ≤ ms ∧ ms ≤ 8640000000000000 }
def day (t : Time) := t.val / 86400000
def timeWithinDay (t : Time) := t.val % 86400000
def weekDay (t : Time) := (day t + 4) % 7
def hourFromTime (t : Time) := t.val / 3600000 % 24
def minuteFromTime (t : Time) := t.val / 60000 % 60
def secondFromTime (t : Time) := t.val / 1000 % 60
def millisecondFromTime (t : Time) := t.val % 1000

def isLeapYear (y : Int) : Bool :=
  decide (y % 400 = 0 ∨ (y % 100 ≠ 0 ∧ y % 4 = 0))
def dayFromYear (y : Int) : Int :=
  365*(y-1970) + (y-1969)/4 - (y-1901)/100 + (y-1601)/400
def timeFromYear (y : Int) := Number.ofInt (86400000 * dayFromYear y)

theorem year_length (y : Int) :
    dayFromYear (y+1) - dayFromYear y = if isLeapYear y then 366 else 365 := by
  simp only [isLeapYear,decide_eq_true_eq,dayFromYear]
  split <;> omega

theorem four_centuries (y : Int) : dayFromYear (y+400) = dayFromYear y + 146097 := by
  unfold dayFromYear; omega

theorem year_lt {a b : Int} (h : a < b) : dayFromYear a < dayFromYear b := by
  unfold dayFromYear; omega

/-- Search a bracketing pair of January firsts. The return type certifies
the result, including for instants before the epoch. -/
def bracket (d lo hi : Int) (l : dayFromYear lo ≤ d) (u : d < dayFromYear hi) :
    { y : Int // dayFromYear y ≤ d ∧ d < dayFromYear (y+1) } :=
  if h : hi ≤ lo + 1 then
    ⟨lo,l,by
      by_cases he : hi = lo + 1
      · exact he ▸ u
      have := year_lt (show hi < lo + 1 by omega); omega⟩
  else
    let mid := (lo + hi) / 2
    if hm : dayFromYear mid ≤ d then bracket d mid hi hm u
    else bracket d lo mid l (by omega)
termination_by (hi-lo).toNat
decreasing_by all_goals omega

def yearWitness (t : Time) :=
  bracket (day t) (-271822) 275761
    (by have := t.property; unfold day dayFromYear; omega)
    (by have := t.property; unfold day dayFromYear; omega)

def yearFromTime (t : Time) := (yearWitness t).val
def dayWithinYear (t : Time) := day t - dayFromYear (yearFromTime t)

theorem largest_year (t : Time) :
    dayFromYear (yearFromTime t) ≤ day t ∧
    ∀ z, dayFromYear z ≤ day t → z ≤ yearFromTime t := by
  have h : dayFromYear (yearFromTime t) ≤ day t ∧ day t < dayFromYear (yearFromTime t+1) :=
    (yearWitness t).property
  refine ⟨h.1, ?_⟩
  intro z hz
  by_cases gt : yearFromTime t + 1 < z
  · have := year_lt gt; omega
  by_cases eq : z = yearFromTime t + 1
  · rw [eq] at hz; omega
  omega

theorem ordinal_bounds (t : Time) : 0 ≤ dayWithinYear t ∧
    dayWithinYear t < (if isLeapYear (yearFromTime t) then 366 else 365) := by
  rw [← year_length]
  unfold dayWithinYear yearFromTime
  have := (yearWitness t).property; omega

def monthStart (y : Int) (m : Fin 12) : Int :=
  let k := if isLeapYear y && m.val ≥ 2 then 1 else 0
  #[0,31,59,90,120,151,181,212,243,273,304,334][m.val]'(by exact m.isLt) + k

def monthFromTime (t : Time) : Fin 12 :=
  let d := dayWithinYear t
  let k : Int := if isLeapYear (yearFromTime t) then 1 else 0
  if d < 31 then 0 else if d < 59+k then 1 else if d < 90+k then 2
  else if d < 120+k then 3 else if d < 151+k then 4 else if d < 181+k then 5
  else if d < 212+k then 6 else if d < 243+k then 7 else if d < 273+k then 8
  else if d < 304+k then 9 else if d < 334+k then 10 else 11

def dateFromTime (t : Time) :=
  dayWithinYear t - monthStart (yearFromTime t) (monthFromTime t) + 1

theorem split_day (t : Time) : 86400000 * day t + timeWithinDay t = t.val := by
  unfold day timeWithinDay; omega

def makeTime (h m s ms : Number) : Number :=
  if h.isFinite && m.isFinite && s.isFinite && ms.isFinite then
    let term := fun (x : Number) (n : Int) => (Number.ofInt x.intForBits).multiply (Number.ofInt n)
    (((term h 3600000).add (term m 60000)).add (term s 1000)).add (Number.ofInt ms.intForBits)
  else .nan

def makeDay (year month date : Number) : Number := Id.run do
  if !(year.isFinite && month.isFinite && date.isFinite) then return .nan
  let m := month.intForBits
  let y := (Number.ofInt year.intForBits).add (Number.ofInt (m / 12))
  if !y.isFinite then return .nan
  let first := dayFromYear y.intForBits + monthStart y.intForBits ⟨(m%12).toNat, by omega⟩
  if first.natAbs > 100000000 then return .nan
  return ((Number.ofInt first).add (Number.ofInt date.intForBits)).subtract .one

def makeDate (d t : Number) : Number :=
  let tv := (d.multiply (Number.ofInt 86400000)).add t
  if d.isFinite && t.isFinite && tv.isFinite then tv else .nan

def makeFullYear (y : Number) : Number :=
  let z := y.intForBits
  if !y.isFinite then .nan
  else Number.ofInt (if 0 ≤ z ∧ z ≤ 99 then 1900 + z else z)

def timeClip : Number → Number
  | .finite s m =>
    if Number.ticks m > 8640000000000000 * Number.scale then .nan
    else Number.ofInt (Number.signed s (Number.ticks m / Number.scale))
  | _ => .nan
theorem year_range (t : Time) : -271821 ≤ yearFromTime t ∧ yearFromTime t ≤ 275760 := by
  have ct := t.property
  have lo : dayFromYear (-271821) ≤ day t := by
    unfold dayFromYear day; omega
  have hi : day t < dayFromYear 275761 := by
    unfold dayFromYear day; omega
  refine ⟨(largest_year t).2 _ lo,?_⟩
  have a := (largest_year t).1
  by_cases gt : yearFromTime t ≤ 275760
  · exact gt
  have b : 275761 ≤ yearFromTime t := by omega
  by_cases h : 275761 = yearFromTime t
  · rw [← h] at a; omega
  · have := year_lt (show 275761 < yearFromTime t by omega)
    omega

end Ecma262.Date
