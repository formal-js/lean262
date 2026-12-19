module

public import Ecma262.Date
public import Ecma262.ParseNumeric
public import Ecma262.ValueDomain.DateAudit.Search

@[expose] public section

namespace Ecma262.TimeZone

def hoursPerDay : Int := 24
def minutesPerHour : Int := 60
def secondsPerMinute : Int := 60
def millisecondsPerSecond : Int := 1000
def millisecondsPerMinute : Int := millisecondsPerSecond * secondsPerMinute
def millisecondsPerHour : Int := millisecondsPerMinute * minutesPerHour
def millisecondsPerDay : Int := millisecondsPerHour * hoursPerDay
def nanosecondsPerMicrosecond : Int := 1000
def nanosecondsPerMillisecond : Int := 1000000
def nanosecondsPerSecond : Int := nanosecondsPerMillisecond * millisecondsPerSecond
def nanosecondsPerDay : Int := nanosecondsPerMillisecond * millisecondsPerDay
def maxEpochNanoseconds : Int := 100000000 * nanosecondsPerDay
def minEpochNanoseconds : Int := -maxEpochNanoseconds
abbrev EpochNanoseconds := {ns : Int // minEpochNanoseconds ≤ ns ∧ ns ≤ maxEpochNanoseconds}

structure ISODateTime where
  year : Int
  month : {m : Int // 1 ≤ m ∧ m ≤ 12}
  day : {d : Int // 1 ≤ d ∧ d ≤ 31}
  hour : Fin 24
  minute : Fin 60
  second : Fin 60
  millisecond : Fin 1000
  microsecond : Fin 1000
  nanosecond : Fin 1000

/-- The operation's assertion and result domain are explicit. Invalid
arguments yield no epoch count, including overflow in the last millisecond. -/
def getUTCEpochNanoseconds (f : ISODateTime) : Option EpochNanoseconds := do
  let date := Date.makeDay (.ofInt f.year) (.ofInt (f.month.val-1)) (.ofInt f.day.val)
  let time := Date.makeTime (.ofInt f.hour.val) (.ofInt f.minute.val)
    (.ofInt f.second.val) (.ofInt f.millisecond.val)
  let ms := Date.makeDate date time
  unless ms.isIntegral do return ← none
  let ns := ms.intForBits * nanosecondsPerMillisecond +
    f.microsecond.val * nanosecondsPerMicrosecond + f.nanosecond.val
  if h : minEpochNanoseconds ≤ ns ∧ ns ≤ maxEpochNanoseconds then return ⟨ns,h⟩
  return ← none

/- Local times can lie outside the clipped range Date.Time, including
immediately beyond both endpoints. Retain the full integer millisecond. -/
def day (ms : Int) := ms / 86400000
def timeWithinDay (ms : Int) := ms % 86400000
def weekDay (ms : Int) := (day ms + 4) % 7
def hourFromTime (ms : Int) := ms / 3600000 % 24
def minuteFromTime (ms : Int) := ms / 60000 % 60
def secondFromTime (ms : Int) := ms / 1000 % 60
def millisecondFromTime (ms : Int) := ms % 1000

def yearWitness (ms : Int) :=
  let d := day ms
  Date.bracket d (-(d.natAbs : Int)) (1971 + (d.natAbs : Int))
    (by unfold Date.dayFromYear; omega)
    (by unfold Date.dayFromYear; omega)

def yearFromTime (ms : Int) := (yearWitness ms).val
def dayWithinYear (ms : Int) := day ms - Date.dayFromYear (yearFromTime ms)

def monthFromTime (ms : Int) : Fin 12 :=
  let d := dayWithinYear ms
  let k : Int := if Date.isLeapYear (yearFromTime ms) then 1 else 0
  if d < 31 then 0 else if d < 59+k then 1 else if d < 90+k then 2
  else if d < 120+k then 3 else if d < 151+k then 4 else if d < 181+k then 5
  else if d < 212+k then 6 else if d < 243+k then 7 else if d < 273+k then 8
  else if d < 304+k then 9 else if d < 334+k then 10 else 11

def dateFromTime (ms : Int) :=
  dayWithinYear ms - Date.monthStart (yearFromTime ms) (monthFromTime ms) + 1

theorem year_agrees (t : Date.Time) : yearFromTime t.val = Date.yearFromTime t := by
  have f : Date.dayFromYear (yearFromTime t.val) ≤ Date.day t ∧
      Date.day t < Date.dayFromYear (yearFromTime t.val + 1) := (yearWitness t.val).property
  obtain ⟨before,largest⟩ := Date.largest_year t
  have := largest _ f.left
  by_cases lt : yearFromTime t.val + 1 < Date.yearFromTime t
  · have := Date.year_lt lt; omega
  by_cases eq : yearFromTime t.val + 1 = Date.yearFromTime t
  · rw [eq] at f; omega
  omega

theorem ordinal_agrees (t : Date.Time) : dayWithinYear t.val = Date.dayWithinYear t := by
  unfold dayWithinYear Date.dayWithinYear
  rw [year_agrees]
  rfl

theorem month_agrees (t : Date.Time) : monthFromTime t.val = Date.monthFromTime t := by
  unfold monthFromTime Date.monthFromTime
  rw [year_agrees,ordinal_agrees]

theorem date_agrees (t : Date.Time) : dateFromTime t.val = Date.dateFromTime t := by
  unfold dateFromTime Date.dateFromTime
  rw [year_agrees,ordinal_agrees,month_agrees]

theorem clock_agrees (t : Date.Time) :
    (day t.val,timeWithinDay t.val,weekDay t.val,hourFromTime t.val,minuteFromTime t.val,
      secondFromTime t.val,millisecondFromTime t.val) =
    (Date.day t,Date.timeWithinDay t,Date.weekDay t,Date.hourFromTime t,Date.minuteFromTime t,
      Date.secondFromTime t,Date.millisecondFromTime t) := rfl

structure ParsedOffset where
  negative : Bool
  hours : Fin 24
  minutes : Fin 60
  seconds : Fin 60
  nanoseconds : Fin 1000000000
  deriving DecidableEq

def ParsedOffset.value (o : ParsedOffset) : Int :=
  let magnitude := ((o.hours.val * 60 + o.minutes.val) * 60 + o.seconds.val) * 1000000000
    + o.nanoseconds.val
  Number.signed o.negative magnitude

theorem ParsedOffset.bound (o : ParsedOffset) :
    -nanosecondsPerDay < o.value ∧ o.value < nanosecondsPerDay := by
  unfold value Number.signed
  rw [show nanosecondsPerDay = 86400000000000 by decide]
  dsimp only
  split <;> omega

def twoDigits (limit a b : Nat) : Option (Fin limit) := do
  guard (48 ≤ a ∧ a ≤ 57 ∧ 48 ≤ b ∧ b ≤ 57)
  let n := (a-48)*10 + (b-48)
  if h : n < limit then return ⟨n,h⟩
  return ← none

def fractionalPart : List Nat → Option (Fin 1000000000)
  | [] => some 0
  | sep :: digits => do
    guard ((sep = 46 ∨ sep = 44) ∧ 1 ≤ digits.length ∧ digits.length ≤ 9)
    let padded := (digits ++ List.replicate 9 48).take 9
    let ns ← NumericText.readDigits decimal padded
    if h : ns < 1000000000 then return ⟨ns,h⟩
    return ← none

def afterSeparator (extended : Bool) (xs : List Nat) : Option (List Nat) := do
  unless extended do return xs
  let 58 :: more := xs | none
  return more

/-- UTCOffset, including the shared Extended parameter of both
TimeSeparator productions. A fraction requires the seconds component. -/
def parseOffset (s : JSString) : Option ParsedOffset := do
  let sign :: h1 :: h2 :: rest := s.val.map Fin.val | none
  guard (sign = 43 ∨ sign = 45)
  let negative := sign == 45
  let hours ← twoDigits 24 h1 h2
  if rest.isEmpty then return ⟨negative,hours,0,0,0⟩
  let extended := rest.head? == some 58
  let a :: b :: tail ← afterSeparator extended rest | none
  let minutes ← twoDigits 60 a b
  if tail.isEmpty then return ⟨negative,hours,minutes,0,0⟩
  let x :: y :: fraction ← afterSeparator extended tail | none
  let seconds ← twoDigits 60 x y
  return ⟨negative,hours,minutes,seconds,← fractionalPart fraction⟩

/-- ParseText(s, |UTCOffset|) returns a Parse Node. The draft uses this
test to identify offset time zones, and it decides the offset branch of
LocalTime, UTC and TimeZoneString. ValueDomain.DateAudit.Offset proves
the equivalence with the generated grammar. -/
def parsesAsUTCOffset (s : JSString) : Bool := (parseOffset s).isSome

/-- ParseText(s, |UTCOffset|) followed by the syntax-directed operation
ParseTimeZoneOffsetString of the resulting Parse Node. The result is
none exactly when ParseText returns a List of errors.
ValueDomain.DateAudit.Offset.agrees relates it to the operation's steps
on every derivation. -/
def parseTimeZoneOffsetString (s : JSString) : Option Int := (parseOffset s).map ParsedOffset.value

theorem offset_exists (s : JSString) :
    parsesAsUTCOffset s ↔ ∃ n, parseTimeZoneOffsetString s = some n := by
  cases h : parseOffset s <;> simp [parsesAsUTCOffset,parseTimeZoneOffsetString,h]

theorem offset_bound (s : JSString) (h : parseTimeZoneOffsetString s = some n) :
    -nanosecondsPerDay < n ∧ n < nanosecondsPerDay := by
  obtain ⟨o,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact o.bound


def utcIdentifier : JSString := ⟨[85,84,67],by decide⟩

structure IdentifierRecord where
  identifier : JSString
  primaryIdentifier : JSString
  deriving DecidableEq

def utcRecord : IdentifierRecord := ⟨utcIdentifier,utcIdentifier⟩

/-- Political rules and their complete inverse. The wall coordinate is ISO
civil time expressed as nanoseconds relative to 1970-01-01, with no offset
applied. This includes dates just beyond the limits of Date.Time. -/
structure Zone where
  offset : Int → Int
  instants : Int → List Int
  ordered : ∀ wall, (instants wall).Pairwise (· < ·)
  complete : ∀ wall ns, ns ∈ instants wall ↔ ns + offset ns = wall

def getNamedTimeZoneOffsetNanoseconds (z : Zone) (ns : EpochNanoseconds) := z.offset ns.val
/-- Wall time is an unbounded coordinate. Limiting it to epoch bounds
before subtracting the offset would lose instants at the range endpoints. -/
def ISODateTime.wall (f : ISODateTime) : Int :=
  let month : Fin 12 := ⟨(f.month.val-1).toNat,by have := f.month.property; omega⟩
  let days := Date.dayFromYear f.year + Date.monthStart f.year month + f.day.val - 1
  let seconds : Int := ((f.hour.val : Int) * 60 + f.minute.val) * 60 + f.second.val
  days * nanosecondsPerDay + seconds * nanosecondsPerSecond +
    f.millisecond.val * nanosecondsPerMillisecond +
    f.microsecond.val * nanosecondsPerMicrosecond + f.nanosecond.val

def epochCount? (ns : Int) : Option EpochNanoseconds :=
  if h : minEpochNanoseconds ≤ ns ∧ ns ≤ maxEpochNanoseconds then some ⟨ns,h⟩ else none

/-- UTC uses the same bounded inverse as GetNamedTimeZoneEpochNanoseconds.
Only the resulting instants are filtered. The wall coordinate itself
need not be an epoch nanoseconds count. -/
def Zone.possible (z : Zone) (wall : Int) : List EpochNanoseconds :=
  (z.instants wall).filterMap epochCount?

theorem Zone.possible_mem (z : Zone) (wall : Int) (ns : EpochNanoseconds) :
    ns ∈ z.possible wall ↔ ns.val + z.offset ns.val = wall := by
  rw [Zone.possible,List.mem_filterMap,← z.complete]
  constructor
  · rintro ⟨i,mem,eq⟩
    unfold epochCount? at eq
    split at eq
    · cases eq; exact mem
    contradiction
  exact fun h => ⟨ns.val,h,by simp [epochCount?,ns.property]⟩

theorem Zone.possible_ordered (z : Zone) (wall : Int) :
    (z.possible wall).Pairwise (fun a b => a.val < b.val) := by
  refine List.Pairwise.filterMap epochCount? ?_ (z.ordered wall)
  intro a b lt x hx y hy
  unfold epochCount? at hx hy
  split at hx <;> split at hy <;> try contradiction
  cases hx; cases hy
  exact lt

theorem Zone.possible_nonempty (z : Zone) (wall : Int) :
    z.possible wall ≠ [] ↔ ∃ i : EpochNanoseconds, i.val + z.offset i.val = wall := by
  simp only [← z.possible_mem]
  cases z.possible wall <;>simp

/-- All matching instants within the epoch nanoseconds domain. The ordered
inverse itself remains unbounded for UTC(t), whose input is any Number. -/
def getNamedTimeZoneEpochNanoseconds (z : Zone) (f : ISODateTime) : List EpochNanoseconds :=
  z.possible f.wall

theorem Zone.possible_named (z : Zone) (f : ISODateTime) :
    z.possible f.wall = getNamedTimeZoneEpochNanoseconds z f := rfl

/-- The default operation has a single available named zone, UTC.
The outer Option tracks GetUTCEpochNanoseconds' assertion and domain. -/
def defaultNamedTimeZoneEpochNanoseconds (f : ISODateTime) : Option (List EpochNanoseconds) :=
  (getUTCEpochNanoseconds f).map (fun ns => [ns])

theorem namedEpoch_mem (z : Zone) (f : ISODateTime) (ns : EpochNanoseconds) :
    ns ∈ getNamedTimeZoneEpochNanoseconds z f ↔
      ns.val + getNamedTimeZoneOffsetNanoseconds z ns = f.wall := by
  exact z.possible_mem f.wall ns

/-- A concrete transition. Positive changes skip a wall interval, negative
ones repeat it. Chronological order follows from the UTC cut. -/
def transition (cut old next : Int) : Zone where
  offset := fun ns => if ns < cut then old else next
  instants := fun w => (if w-old < cut then [w-old] else []) ++
    (if cut ≤ w-next then [w-next] else [])
  ordered := by
    intro w
    split <;> split <;> simp <;> omega
  complete := by
    intro w ns
    split <;> split <;> split <;> simp <;> omega


/-- An integral millisecond selects its exact nanosecond. For finer input
this is the index of the half-open nanosecond interval containing it.
The original binary64 value is retained for the final subtraction. -/
def wallNanoseconds (t : Number) : Int :=
  (instantTicks t * nanosecondsPerMillisecond) / Number.scale

def Prior (z : Zone) (t : Number) (ms : Int) :=
  integralMillisecond ms ∧ ms * (Number.scale : Int) < instantTicks t ∧
  z.possible (ms * nanosecondsPerMillisecond) ≠ []

def inPeriod (t : Number) (a b ms : Int) :=
  integralMillisecond ms ∧ ms * (Number.scale : Int) < instantTicks t ∧
  a ≤ ms*nanosecondsPerMillisecond ∧ ms*nanosecondsPerMillisecond ≤ b

/-- Intersection with the admissible wall range is taken *after*
translating by the offset. Strict comparison with the original Number
is tested in exact binary64 units, even for fractional inputs. -/
def periodBefore (t : Number) (a b : Int) : Latest (inPeriod t a b) :=
  let lo := -((-a)/nanosecondsPerMillisecond)
  let hi := min (b/nanosecondsPerMillisecond) ((instantTicks t-1)/Number.scale)
  (ValueDomain.DateAudit.Search.latest lo hi).equiv (by
    intro i
    unfold inRange inPeriod
    dsimp only [lo,hi]
    rw [Int.le_min,Int.le_ediv_iff_mul_le scale_pos]
    unfold nanosecondsPerMillisecond
    refine and_congr_right fun _ => ?_
    omega)

structure Rules extends Zone where
  before : ∀ t, t.isFinite → toZone.possible (wallNanoseconds t) = [] → Latest (Prior toZone t)

def fixedZone (offset : Int) : Zone where
  offset := fun _ => offset
  instants := fun wall => [wall-offset]
  ordered := by simp
  complete := by intro wall ns; simp; omega

def fixedRules (offset : Int) : Rules where
  toZone := fixedZone offset
  before := fun t _ _ =>
    (periodBefore t (minEpochNanoseconds+offset) (maxEpochNanoseconds+offset)).equiv (by
      intro ms
      unfold inPeriod Prior
      rw [Zone.possible_nonempty]
      simp only [fixedZone]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      constructor
      · intro h; exact ⟨⟨ms*nanosecondsPerMillisecond-offset,by omega⟩,by simp⟩
      rintro ⟨i,e⟩; have := i.property;omega)

def transitionRules (cut old next : Int) : Rules where
  toZone := transition cut old next
  before := fun t _ _ =>
    let left := periodBefore t (minEpochNanoseconds+old) (min maxEpochNanoseconds (cut-1)+old)
    let right := periodBefore t (max minEpochNanoseconds cut+next) (maxEpochNanoseconds+next)
    (left.combine right).equiv (by
      intro ms
      unfold Prior inPeriod
      rw [Zone.possible_nonempty]
      simp only [transition]
      constructor
      · rintro (⟨p,e,h⟩|⟨p,e,h⟩)
        · refine ⟨p,e,⟨ms*nanosecondsPerMillisecond-old,by omega⟩,?_⟩
          dsimp only
          split <;> omega
        · refine ⟨p,e,⟨ms*nanosecondsPerMillisecond-next,by omega⟩,?_⟩
          dsimp only
          split <;> omega
      rintro ⟨p,e,i,g⟩
      have := i.property
      split at g
      · exact .inl ⟨p,e,by omega⟩
      · exact .inr ⟨p,e,by omega⟩)

/-- Entries are in lexicographic code unit order, identifiers are unique,
and each alias resolves to an available primary with identical rules. -/
structure Database where
  identifiers : List IdentifierRecord
  ascii : ∀ entry ∈ identifiers, ∀ u ∈ entry.identifier.val, u.val < 128
  sorted : identifiers.Pairwise (fun x y => x.identifier.val < y.identifier.val)
  primary : ∀ entry ∈ identifiers, ⟨entry.primaryIdentifier,entry.primaryIdentifier⟩ ∈ identifiers
  includesUTC : utcRecord ∈ identifiers
  rules : JSString → Rules
  aliases : ∀ entry ∈ identifiers, rules entry.identifier = rules entry.primaryIdentifier
  utc : rules utcIdentifier = fixedRules 0

def utcDatabase : Database where
  identifiers := [utcRecord]
  ascii := by simp [utcRecord,utcIdentifier]; grind
  sorted := by simp
  primary := by simp [utcRecord]
  includesUTC := by simp
  rules := fun _ => fixedRules 0
  aliases := by intros; rfl
  utc := rfl

inductive System where
  | onlyUTC
  | configured (database : Database) (current : JSString)
      (valid : parsesAsUTCOffset current ∨ ⟨current,current⟩ ∈ database.identifiers)

def utcOnly : System := .onlyUTC

def System.database : System → Database
  | .onlyUTC => utcDatabase
  | .configured db _ _ => db

def availableNamedTimeZoneIdentifiers (sys : System) : List IdentifierRecord :=
  sys.database.identifiers

def systemTimeZoneIdentifier : System → JSString
  | .onlyUTC => utcIdentifier
  | .configured _ current _ => current

theorem system_identifier_valid (sys : System) :
    let id := systemTimeZoneIdentifier sys
    parsesAsUTCOffset id ∨ ⟨id,id⟩ ∈ availableNamedTimeZoneIdentifiers sys := by
  cases sys with
  | onlyUTC => exact Or.inr utcDatabase.includesUTC
  | configured _ _ h => exact h

/-- The last valid instant for the largest earlier integral wall
reading. A missing predecessor is not itself an epoch count. -/
def priorInstant? (z : Zone) (t : Number) : Latest (Prior z t) → Option EpochNanoseconds
  | .absent _ => none
  | .found ms ok _ => some ((z.possible (ms*nanosecondsPerMillisecond)).getLast ok.2.2)

/-- Selection on a bounded list of instants, without clipping t. -/
def disambiguatedInstant? (z : Rules) (t : Number) (finite : t.isFinite) :
    Option EpochNanoseconds :=
  match h : z.possible (wallNanoseconds t) with
  | i :: _ => some i
  | [] => priorInstant? z.toZone t (z.before t finite h)

def offsetMilliseconds (ns : Int) := ns.tdiv nanosecondsPerMillisecond

def localOffsetNanoseconds (sys : System) (tv : Number) : Int :=
  let id := systemTimeZoneIdentifier sys
  match parseTimeZoneOffsetString id with
  | some ns => ns
  | none => (sys.database.rules id).offset (wallNanoseconds tv)

def localTime (sys : System) (tv : Number) : Number :=
  tv.add (.ofInt (offsetMilliseconds (localOffsetNanoseconds sys tv)))

def utcOffsetNanoseconds? (sys : System) (t : Number) (finite : t.isFinite) : Option Int := do
  let id := systemTimeZoneIdentifier sys
  match parseTimeZoneOffsetString id with
  | some ns => return ns
  | none =>
    let zone := sys.database.rules id
    -- MillisecondFromTime must supply an integer to the named-zone operation.
    if !t.isIntegral then return ← none
    return zone.offset (← disambiguatedInstant? zone t finite).val

/-- The draft requires selecting a predecessor even if there is no
earlier representable wall reading with a bounded epoch count. In this
case the required witness does not exist. Also, UTC accepts any Number,
but MillisecondFromTime and the named lookup require integral milliseconds
(lines 34108–34116, 34191 and 34379 of the draft). An explicit NaN result of
the algorithm remains distinct from absence of a result. -/
def utc? (sys : System) (t : Number) : Option Number := do
  if finite : t.isFinite then
    let ns ← utcOffsetNanoseconds? sys t finite
    return t.subtract (.ofInt (offsetMilliseconds ns))
  else return .nan

/-- Total projection for calculations on the domain of UTC. Its default
outside this domain is not a specified result. Use utc? to retain failure. -/
def utc (sys : System) (t : Number) : Number := (utc? sys t).getD .nan

theorem utc_of_some {sys t v} (h : utc? sys t = some v) : utc sys t = v := by
  rw [utc,h];rfl

theorem utc_domain {sys t} (h : utc? sys t ≠ none) : utc? sys t = some (utc sys t) := by
  unfold utc
  cases e : utc? sys t
  · contradiction
  rfl

theorem wall_integral (t : Number) (m : Int) (eq : instantTicks t = m * Number.scale) :
    wallNanoseconds t = m * nanosecondsPerMillisecond := by
  unfold wallNanoseconds
  rw [eq,Int.mul_right_comm,Int.mul_ediv_cancel _ (Int.ne_of_gt scale_pos)]

theorem wall_after (t : Number) (m : Int) (h : m * (Number.scale : Int) < instantTicks t) :
    m * nanosecondsPerMillisecond ≤ wallNanoseconds t := by
  apply (Int.le_ediv_iff_mul_le scale_pos).mpr
  rw [Int.mul_right_comm]
  exact Int.mul_le_mul_of_nonneg_right (Int.le_of_lt h) (by decide)

theorem disambiguate_first (z : Rules) (t : Number) (finite : t.isFinite)
    (h : z.possible (wallNanoseconds t) = first :: more) :
    disambiguatedInstant? z t finite = some first := by
  unfold disambiguatedInstant?
  split <;> grind

theorem disambiguate_overlap (z : Rules) (t : Number) (finite : t.isFinite)
    (h : ns ∈ z.possible (wallNanoseconds t)) :
    ∃ i, disambiguatedInstant? z t finite = some i ∧ i.val ≤ ns.val := by
  have ordered := z.possible_ordered (wallNanoseconds t)
  cases he : z.possible (wallNanoseconds t) with
  | nil => simp [he] at h
  | cons i rest =>
    refine ⟨i,disambiguate_first z t finite he,?_⟩
    rw [he,List.pairwise_cons] at ordered
    rw [he,List.mem_cons] at h
    rcases h with rfl | mem
    · exact Int.le_refl _
    · exact Int.le_of_lt (ordered.left _ mem)

theorem disambiguate_gap (z : Rules) (t : Number) (finite : t.isFinite)
    (h : z.possible (wallNanoseconds t) = []) :
    disambiguatedInstant? z t finite = priorInstant? z.toZone t (z.before t finite h) := by
  unfold disambiguatedInstant?
  split
  · grind
  rfl

theorem gap_uses_before_offset (z : Rules) (t : Number) (finite : t.isFinite)
    (h : z.possible (wallNanoseconds t) = [])
    (picked : disambiguatedInstant? z t finite = some i) :
    ∃ ms, Prior z.toZone t ms ∧ (∀ j, Prior z.toZone t j → j ≤ ms) ∧
      i.val + z.offset i.val = ms * nanosecondsPerMillisecond ∧
      ∀ k ∈ z.possible (ms*nanosecondsPerMillisecond), k.val ≤ i.val := by
  rw [disambiguate_gap z t finite h] at picked
  cases g : z.before t finite h with
  | absent => rw [g] at picked;contradiction
  | found ms ok last =>
    rw [g,priorInstant?] at picked
    cases picked
    refine ⟨ms,ok,last,(z.possible_mem ..).mp (List.getLast_mem _),?_⟩
    have o := z.possible_ordered (ms*nanosecondsPerMillisecond)
    intro k mem
    have p := List.dropLast_concat_getLast ok.2.2
    rw [← p,List.pairwise_append] at o
    rw [← p,List.mem_append,List.mem_singleton] at mem
    rcases mem with a|rfl
    · exact Int.le_of_lt (o.2.2 k a _ (.head _))
    exact Int.le_refl _

theorem disambiguate_none (z : Rules) (t : Number) (finite : t.isFinite) :
    disambiguatedInstant? z t finite = none ↔
      z.possible (wallNanoseconds t) = [] ∧ ∀ i, ¬ Prior z.toZone t i := by
  cases h : z.possible (wallNanoseconds t) with
  | cons i rest => simp [disambiguate_first z t finite h]
  | nil =>
    rw [disambiguate_gap z t finite h]
    cases z.before t finite h with
    | found ms valid _ => exact iff_of_false (by intro e;contradiction) (fun g => g.2 ms valid)
    | absent e => exact iff_of_true rfl ⟨rfl,e⟩

theorem unique_identifiers (db : Database) : (db.identifiers.map IdentifierRecord.identifier).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply db.sorted.imp
  intro a b lt eq
  rw [eq] at lt
  exact (List.lt_irrefl _) lt

/-- The index preserves every comparison with an integral nanosecond
transition. This also covers negative instants between nanoseconds. -/
theorem wall_before_transition (t : Number) (cut : Int) :
    wallNanoseconds t < cut ↔
      instantTicks t * nanosecondsPerMillisecond < cut * (Number.scale : Int) :=
  Int.ediv_lt_iff_lt_mul scale_pos

theorem offset_interval (t : Number) :
    let n := wallNanoseconds t
    n * (Number.scale : Int) ≤ instantTicks t * nanosecondsPerMillisecond ∧
    instantTicks t * nanosecondsPerMillisecond < (n+1) * (Number.scale : Int) :=
  ⟨Int.ediv_mul_le _ (Int.ne_of_gt scale_pos),Int.lt_ediv_add_one_mul_self _ scale_pos⟩


theorem wall_of_integral (t : Number) (h : t.isIntegral) :
    wallNanoseconds t = t.intForBits * nanosecondsPerMillisecond := by
  apply wall_integral
  cases t with
  | nan | inf => contradiction
  | finite s m =>
    have e : Number.ticks m / Number.scale * Number.scale = Number.ticks m :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (by simpa [Number.isIntegral] using h))
    cases s <;> simp only [instantTicks,Number.intForBits,Number.signed,ite_true,ite_false,
      Bool.false_eq_true,Int.neg_mul,← Int.natCast_mul,e]

theorem utc_offset (sys : System) (t : Number) (finite : t.isFinite)
    (h : parseTimeZoneOffsetString (systemTimeZoneIdentifier sys) = some ns) :
    utc? sys t = some (t.subtract (.ofInt (offsetMilliseconds ns))) := by
  simp [utc?,utcOffsetNanoseconds?,finite,h]

theorem utc_named (sys : System) (t : Number) (finite : t.isFinite)
    (h : parseTimeZoneOffsetString (systemTimeZoneIdentifier sys) = none) :
    let z := sys.database.rules (systemTimeZoneIdentifier sys)
    utc? sys t = if t.isIntegral then (disambiguatedInstant? z t finite).map
        (fun i => t.subtract (.ofInt (offsetMilliseconds (z.offset i.val))))
      else none := by
  dsimp only
  cases e : t.isIntegral <;> simp only [utc?,utcOffsetNanoseconds?,finite,h,e,ite_true,
    Bool.false_eq_true,ite_false,Bool.not_false,Bool.not_true,dite_true,Option.bind,bind,pure]
  cases disambiguatedInstant? (sys.database.rules _) t finite <;> rfl

end Ecma262.TimeZone
