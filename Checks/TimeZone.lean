import Ecma262.TimeZone
import Ecma262.Runtime.Descriptor

namespace Checks.TimeZone
open Ecma262 Ecma262.TimeZone Ecma262.Runtime

set_option exponentiation.threshold 2200
set_option maxRecDepth 8192

theorem boundaries :
    parseTimeZoneOffsetString (lit "+23:59:59.999999999") = some 86399999999999 ∧
    parseTimeZoneOffsetString (lit "-235959,999999999") = some (-86399999999999) ∧
    parseTimeZoneOffsetString (lit "+00") = some 0 ∧
    parseTimeZoneOffsetString (lit "-00:00:00.1") = some (-100000000) ∧
    parseTimeZoneOffsetString (lit "+0545") = some 20700000000000 := by decide +kernel

theorem rejected :
    [lit "Z",lit "+24",lit "+00:60",lit "-00:00:60",lit "−01",lit "12:30",lit "+01:0203",
     lit "+0102:03",lit "+01:02.1",lit "+010203.",lit "+010203.1234567890",
     lit "+01:02:03.4x"].all (fun s => !parsesAsUTCOffset s) := by decide +kernel

theorem truncate_toward_zero :
    offsetMilliseconds (-1999999) = -1 ∧ offsetMilliseconds 1999999 = 1 ∧
    offsetMilliseconds (-999999) = 0 := by decide +kernel

def plusHour : TimeZone.System :=
  .configured utcDatabase (lit "+01:00") (.inl (by decide +kernel))

theorem endpoint :
    localTime plusHour (Number.ofInt 8640000000000000) = Number.ofInt 8640000003600000 ∧
    utc plusHour (Number.ofInt 8640000003600000) = Number.ofInt 8640000000000000 := by
  decide +kernel

theorem nonfinite (sys : TimeZone.System) (s : Bool) :
    utc sys .nan = .nan ∧ utc sys (.inf s) = .nan := ⟨rfl,rfl⟩

def epochFields : ISODateTime :=
  ⟨1970,⟨1,by decide⟩,⟨1,by decide⟩,0,0,0,0,123,456⟩

theorem split_epoch :
    (getUTCEpochNanoseconds epochFields).map Subtype.val = some 123456 ∧
    (getNamedTimeZoneEpochNanoseconds (fixedRules 0).toZone epochFields).map Subtype.val = [123456] := by
  decide +kernel

theorem defaultEpoch :
    (defaultNamedTimeZoneEpochNanoseconds epochFields).map (List.map Subtype.val) =
      some [123456] := by decide +kernel

theorem chronological (z : Zone) (f : ISODateTime) :
    (getNamedTimeZoneEpochNanoseconds z f).Pairwise (fun a b => a.val < b.val) := by
  exact z.possible_ordered f.wall

def maxEpochFields : ISODateTime :=
  ⟨275760,⟨9,by decide⟩,⟨13,by decide⟩,0,0,0,0,0,0⟩

theorem beyondLastNanosecond :
    getNamedTimeZoneEpochNanoseconds (fixedRules 0).toZone
      {maxEpochFields with nanosecond := 1} = [] ∧
    defaultNamedTimeZoneEpochNanoseconds {maxEpochFields with nanosecond := 1} = none := by
  decide +kernel

theorem boundaryAfterOffset :
    (getNamedTimeZoneEpochNanoseconds (fixedRules 1).toZone
      {maxEpochFields with nanosecond := 1}).map Subtype.val = [maxEpochNanoseconds] := by
  decide +kernel

/- Exactly the two transitions in the draft examples. Each fixture consists
of one transition only and makes no claim about the entire historical zone. -/
def forward := transition 1489302000000000000 (-18000000000000) (-14400000000000)
def backward := transition 1509861600000000000 (-14400000000000) (-18000000000000)

theorem forward_gap (wall : Int) : forward.instants wall = [] ↔
    1489284000000000000 ≤ wall ∧ wall < 1489287600000000000 := by
  simp only [forward,transition]
  split <;> split <;> simp <;> omega

def spring : Rules :=
  transitionRules 1489302000000000000 (-18000000000000) (-14400000000000)

def autumn : Rules :=
  transitionRules 1509861600000000000 (-14400000000000) (-18000000000000)

theorem pre_gap :
    let t := Number.ofInt 1489285800000
    Prior spring.toZone t 1489283999999 ∧
    ∀ other, Prior spring.toZone t other → other ≤ 1489283999999 := by
  intro t
  refine ⟨?_,?_⟩
  · unfold Prior integralMillisecond
    decide +kernel
  intro other h
  have le := wall_after t other h.2.1
  have valid : forward.instants (other * nanosecondsPerMillisecond) ≠ [] := by
    intro no
    apply h.2.2
    change (forward.instants _).filterMap epochCount? = []
    rw [no]; rfl
  have wall : wallNanoseconds t = 1489285800000000000 := by decide +kernel
  rw [ne_eq,forward_gap] at valid
  rw [wall] at le
  unfold nanosecondsPerMillisecond at valid le
  omega

def fixtureName : JSString := ⟨[83],by decide⟩
def fixture (zone : Rules) : Database where
  identifiers := [⟨fixtureName,fixtureName⟩,utcRecord]
  ascii := by simp [utcRecord,utcIdentifier,fixtureName]; grind
  sorted := by decide +kernel
  primary := by simp [utcRecord]
  includesUTC := by simp
  rules := fun name => if name = utcIdentifier then fixedRules 0 else zone
  aliases := by simp [utcRecord]
  utc := by simp

def system (z : Rules) : TimeZone.System :=
  .configured (fixture z) fixtureName (.inr (.head _))

theorem overlap :
    backward.instants 1509845400000000000 = [1509859800000000000,1509863400000000000] ∧
    utc (system autumn) (Number.ofInt 1509845400000) = Number.ofInt 1509859800000 ∧
    localTime (system autumn) (Number.ofInt 1509859800000) =
      localTime (system autumn) (Number.ofInt 1509863400000) := by decide +kernel

theorem skipped :
    forward.instants 1489285800000000000 = [] ∧
    utc (system spring) (Number.ofInt 1489285800000) = Number.ofInt 1489303800000 ∧
    localTime (system spring) (utc (system spring) (Number.ofInt 1489285800000)) =
      Number.ofInt 1489289400000 := by decide +kernel

theorem no_predecessor :
    utc? utcOnly (.ofInt (-8640000000000001)) = none ∧
    utc? utcOnly .nan = some .nan := by decide +kernel

theorem fractional_argument :
    utc? utcOnly (.finite false 0x3fe0000000000000) = none ∧
    utc? plusHour (.finite false 0x3fe0000000000000) =
      some ((Number.finite false 0x3fe0000000000000).subtract (.ofInt 3600000)) := by
  decide +kernel

theorem bounded_first :
    let z := transitionRules (minEpochNanoseconds + 1800000000000) 7200000000000 0
    let t := Number.ofInt (-8639999996400000)
    utc? (system z) t = some t := by decide +kernel

theorem bounded_predecessor :
    let z := transitionRules (maxEpochNanoseconds + 1800000000000) 0 7200000000000
    let t := Number.ofInt 8640000010800000
    utc? (system z) t = some t := by decide +kernel

end Checks.TimeZone
