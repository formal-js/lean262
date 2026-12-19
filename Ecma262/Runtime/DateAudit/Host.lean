module

public import Ecma262.Runtime.DateAudit.Dispatch
public import Ecma262.ValueDomain.DateAudit
public import Ecma262.ValueDomain.DateAudit.Roundtrip

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DateAudit
open TimeZone ValueDomain
open ValueDomain.DateAudit.Roundtrip (delta localUnits)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

/-- The number returned by LocalTime must be integral at each finite
ECMAScript time value. Finiteness alone suffices (proved below). The
result need not lie in the TimeClip interval. -/
def Admissible (sys : System) : Prop :=
  ∀ t : Date.Time, (localTime sys (.ofInt t.val)).isFinite = true

/-- The two Number-to-integer projections used by local calendar and
clock formatting both have to preserve the specified mathematical value. -/
def CalendarInputs (sys : System) (tv : Number) : Prop :=
  let wall := localTime sys tv
  let mag := Number.ofInt (offsetMilliseconds (localOffsetNanoseconds sys tv)).natAbs
  wall.isIntegral = true ∧ mag.isIntegral = true ∧
    mathematical (.number wall) = some (.ofInt wall.intForBits) ∧
    mathematical (.number mag) = some (.ofInt mag.intForBits)

private theorem right_finite (x y : Number) (ok : (x.add y).isFinite) : y.isFinite := by
  cases x <;> cases y <;> first | contradiction | rfl |
    (rw [Number.add] at ok; split at ok <;> contradiction)

private theorem unsigned_finite (i : Int) (ok : (Number.ofInt i).isFinite) :
    (Number.ofInt i.natAbs).isFinite := by
  unfold Number.ofInt Number.roundTicks at ok ⊢
  simp only [Int.natAbs_natCast] at ok ⊢
  split
  · rfl
  next miss => rw [dite_eq_right miss] at ok; contradiction

theorem Admissible.inputs {sys : System} (good : Admissible sys) (t : Date.Time) :
    CalendarInputs sys (.ofInt t.val) := by
  have wall := ValueDomain.DateAudit.local_integral sys t (good t)
  have mag := ValueDomain.DateAudit.integer_round _
    (unsigned_finite (delta sys t) (right_finite (.ofInt t.val) _ (good t)))
  exact ⟨wall,mag,integral_value _ wall,integral_value _ mag⟩

theorem admissible_iff (sys : System) :
    Admissible sys ↔ ∀ tv, Date.isTimeValue tv → tv ≠ .nan → CalendarInputs sys tv := by
  constructor
  · intro good tv valid finite
    obtain ⟨(_|t),rfl⟩ := (Date.timeValue_iff tv).mp valid
    · exact False.elim (finite rfl)
    · exact good.inputs t
  · intro safe t
    have ok := (Date.timeValue_iff (.ofInt t.val)).mpr ⟨some t,rfl⟩
    have fin : Number.ofInt t.val ≠ .nan := by
      intro eq; have := (Date.time_exact t).1; rw [eq] at this; contradiction
    have integer := (safe _ ok fin).1
    generalize localTime sys (.ofInt t.val) = x at integer ⊢
    cases x <;> first | contradiction | rfl

theorem Admissible.of_small {sys : System}
    (small : ∀ t, (delta sys t).natAbs < 86400000) : Admissible sys := by
  intro t
  have range := t.property
  have bd := small t
  change ((Number.ofInt t.val).add (.ofInt (delta sys t))).isFinite
  rw [Date.Exact.add _ _ (by omega) (by omega)]
  exact (Date.Exact.finite_int _ (by omega)).1

theorem Admissible.utc : Admissible utcOnly := by
  apply of_small
  intro t
  change (0 : Int).natAbs < 86400000
  decide


theorem offset_small {sys : System}
    (text : parsesAsUTCOffset (systemTimeZoneIdentifier sys)) (t : Date.Time) :
    (delta sys t).natAbs < 86400000 := by
  obtain ⟨n,ok⟩ := (offset_exists _).mp text
  have bound := offset_bound _ ok
  simp only [delta,localOffsetNanoseconds,ok,offsetMilliseconds,Int.natAbs_tdiv]
  rw [show nanosecondsPerDay = 86400000000000 by decide] at bound
  change n.natAbs / 1000000 < 86400000
  omega

theorem Admissible.offset {sys : System}
    (text : parsesAsUTCOffset (systemTimeZoneIdentifier sys)) : Admissible sys :=
  of_small (offset_small text)

/-- A separate obligation on the optional host label. The full local
rendering is the longest of the three local strings for the same time. -/
def Fits (r : Realm) : Prop :=
  ∀ t : Date.Time, (localUnits r.timeZone r.timeZoneName t).length < 2^53

theorem Fits.of_small {r : Realm} (small : ∀ t, (delta r.timeZone t).natAbs < 86400000)
    (labels : ∀ t : Date.Time, 36 + (LocalDateFn.zoneName
      (r.timeZoneName (.ofInt t.val))).length < 2^53) : Fits r := by
  intro t
  exact Nat.lt_of_le_of_lt (ValueDomain.DateAudit.Roundtrip.local_length
    r.timeZone t r.timeZoneName (small t)) (labels t)

theorem Fits.renderings {r : Realm} (fits : Fits r) (t : Date.Time) :
    let tv := Number.ofInt t.val
    let p := LocalDateFn.localParts r.timeZone tv
    let suffix := LocalDateFn.timeZoneString r.timeZone tv (r.timeZoneName tv)
    (DateFn.dateString p).length < 2^53 ∧
    (DateFn.timeString p ++ suffix).length < 2^53 ∧
    (LocalDateFn.dateUnits r.timeZone tv (r.timeZoneName tv)).length < 2^53 := by
  have full := fits t
  simp only [localUnits,LocalDateFn.dateUnits,List.length_append,List.length_cons,
    List.length_nil] at full ⊢
  omega

/-- A local component getter after installed dispatch. The integer used
for the calendar is the exact real value of the rounded LocalTime. -/
theorem Linked.local_component {initial r : Realm} {h final : Heap} {opts : ScriptSyntax.Options}
    {policy : Option Sort.Policy} {host : Host} {fn obj : ObjectId} {c : Cell} {field : DateComponent}
    (link : Linked r h (.zone (.get field)) fn) (good : Admissible r.timeZone)
    (t : Date.Time) (live : h.objects obj = some c) (slot : c.dateValue = some (.ofInt t.val)) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object fn) (.object obj) args)
      final (.ok v) ↔
    final = h ∧ ∃ ms, mathematical (.number (localTime r.timeZone (.ofInt t.val))) =
      some (.ofInt ms) ∧
      v = .number (.ofInt (DateFn.fieldValue (LocalDateFn.parts ms) field)) := by
  have value := (good.inputs t).2.2.1
  rw [link.normal_iff,value]
  have no := ValueDomain.DateAudit.Roundtrip.not_nan t
  simp only [action,snapshot (h := WeakConstructors.enter h r fn) live slot,
    zoneEffect,localResult,no,Bool.false_eq_true,ite_false,ReferenceRecords.success,
    Except.ok.injEq,Option.some.injEq,Real.ofInt_inj,exists_eq_left']
  constructor
  · rintro ⟨last,⟨rfl,eq⟩,done⟩; exact ⟨done,eq⟩
  · rintro ⟨done,eq⟩; exact ⟨_,⟨rfl,eq⟩,done⟩


/-- The three installed local formatters have a common domain, with the
full clock and date output imposing the strongest String bound. -/
inductive Display where
  | calendar | clock | full

def Display.operation : Display → LocalDateMethod
  | .calendar => .toDateString
  | .clock => .toTimeString
  | .full => .toString

def Display.units (r : Realm) (tv : Number) : Display → Units
  | .calendar => DateFn.dateString (LocalDateFn.localParts r.timeZone tv)
  | .clock => DateFn.timeString (LocalDateFn.localParts r.timeZone tv) ++
    LocalDateFn.timeZoneString r.timeZone tv (r.timeZoneName tv)
  | .full => LocalDateFn.dateUnits r.timeZone tv (r.timeZoneName tv)

theorem Display.valid {r : Realm} (fits : Fits r) (t : Date.Time) (style : Display) :
    (style.units r (.ofInt t.val)).length < 2^53 := by
  obtain ⟨a,b,c⟩ := fits.renderings t
  cases style with
  | calendar => exact a
  | clock => exact b
  | full => exact c

theorem Linked.display {initial r : Realm} {h final : Heap} {opts : ScriptSyntax.Options}
    {policy : Option Sort.Policy} {host : Host} {fn obj : ObjectId} {c : Cell}
    (style : Display) (link : Linked r h (.zone style.operation) fn)
    (t : Date.Time) (live : h.objects obj = some c) (slot : c.dateValue = some (.ofInt t.val)) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object fn) (.object obj) args)
      final (.ok (.string text)) ↔
    final = h ∧ text.val = style.units r (.ofInt t.val) := by
  rw [link.normal_iff]
  have no := ValueDomain.DateAudit.Roundtrip.not_nan t
  have rule (m) : action (ecmaDispatch initial opts host policy) r (.object obj) args
      (.zone style.operation) (WeakConstructors.enter h r fn) m (.ok (.string text)) ↔
      m = WeakConstructors.enter h r fn ∧ text.val = style.units r (.ofInt t.val) := by
    rw [action,snapshot (h := WeakConstructors.enter h r fn) live slot]
    have render (units : Units) : rendered units (WeakConstructors.enter h r fn) m
        (.ok (.string text)) ↔ m = WeakConstructors.enter h r fn ∧ text.val = units := by
      rw [rendered,ReferenceRecords.followed_ok]
      constructor
      · rintro ⟨mid,x,⟨rfl,y,eq,e⟩,rfl,f⟩
        cases e; cases f
        exact ⟨rfl,eq⟩
      · rintro ⟨rfl,eq⟩
        exact ⟨_,text,⟨rfl,text,eq,rfl⟩,rfl,rfl⟩
    cases style <;> simp only [Display.operation,zoneEffect,formatted,no,
      Bool.false_eq_true,ite_false] <;> exact render _
  simp only [rule]
  constructor
  · rintro ⟨m,⟨rfl,eq⟩,done⟩; exact ⟨done,eq⟩
  · rintro ⟨done,eq⟩; exact ⟨_,⟨rfl,eq⟩,done⟩

theorem Linked.displays {initial r : Realm} {h : Heap} {opts : ScriptSyntax.Options}
    {policy : Option Sort.Policy} {host : Host} {fn obj : ObjectId} {c : Cell}
    (style : Display) (link : Linked r h (.zone style.operation) fn)
    (good : Admissible r.timeZone) (fits : Fits r) (t : Date.Time) (live : h.objects obj = some c)
    (slot : c.dateValue = some (.ofInt t.val)) :
    CalendarInputs r.timeZone (.ofInt t.val) ∧
    ∃ text, Runs (ecmaDispatch initial opts host policy) h (call (.object fn) (.object obj) args)
      h (.ok (.string text)) ∧ text.val = style.units r (.ofInt t.val) :=
  ⟨good.inputs t,⟨_,Display.valid fits t style⟩,(link.display style t live slot).mpr ⟨rfl,rfl⟩,rfl⟩

end Ecma262.Runtime.DateAudit
