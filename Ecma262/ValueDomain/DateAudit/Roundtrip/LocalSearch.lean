module

public import Ecma262.ValueDomain.DateAudit.Roundtrip.LocalFields

@[expose] public section

namespace Ecma262.ValueDomain.DateAudit.Roundtrip
open Ecma262.Runtime Ecma262.Runtime.DateFn TimeZone

def count (d : Int) : Nat := if d < 0 then 60 else 59

def corrected (d : Int) (i : Nat) :=
  printed d + Number.signed (decide (d < 0)) ((i+1)*1000)

/-- HHMM discards the magnitude's sub-minute part, while displaying
calendar seconds rounds down towards the past. For a negative sub-second
offset the difference can consequently reach a full minute. -/
theorem corrections (d : Int) :
    floorSecond (printed d) = floorSecond d ∨
    ∃ i ∈ List.range (count d), floorSecond (corrected d i) = floorSecond d := by
  unfold floorSecond corrected printed count Number.signed
  simp only [decide_eq_true_eq,List.mem_range]
  split
  next negative =>
    by_cases eq : -(↑(d.natAbs / 60000 * 60000 : Nat) : Int) / 1000 = d / 1000
    · exact .inl (by omega)
    exact .inr ⟨(-(d/1000) - (d.natAbs / 60000 : Nat) * 60 - 1).toNat,by omega,by omega⟩
  next positive =>
    by_cases eq : (↑(d.natAbs / 60000 * 60000 : Nat) : Int) / 1000 = d / 1000
    · exact .inl (by omega)
    exact .inr ⟨(d/1000 - (d.natAbs / 60000 : Nat) * 60 - 1).toNat,by omega,by omega⟩

def localUnits (sys : System) (name : Number → Option JSString) (t : Date.Time) :=
  LocalDateFn.dateUnits sys (.ofInt t.val) (name (.ofInt t.val))

theorem check_exact (sys : System) (name : Number → Option JSString) (t : Date.Time)
    (whole : Date.millisecondFromTime t = 0) {d k : Int}
    (same : floorSecond k = floorSecond d) :
    DateParse.checkLocal sys name (localUnits sys name t) (floorSecond (t.val + d)) k =
      some (.ofInt t.val) := by
  unfold Date.millisecondFromTime at whole
  have eq : DateParse.undoDisplayedOffset (floorSecond (t.val + d)) k = t.val := by
    unfold DateParse.undoDisplayedOffset floorSecond at *
    omega
  simp only [DateParse.checkLocal,eq,clipped,not_nan,localUnits,and_self,ite_true]

theorem check_valid (sys : System) (name : Number → Option JSString) {t : Date.Time}
    {d k : Int} {n : Number}
    (success : DateParse.checkLocal sys name (localUnits sys name t) (floorSecond (t.val + d)) k =
      some n) :
    ∃ u : Date.Time, n = Number.ofInt u.val ∧ Date.millisecondFromTime u = 0 ∧
      localUnits sys name u = localUnits sys name t := by
  let z := DateParse.undoDisplayedOffset (floorSecond (t.val + d)) k
  have valid := DateParse.checkLocal_sound _ _ _ _ _ _ success
  unfold DateParse.checkLocal at success
  dsimp only at success
  split at success
  · have found : DateParse.clipped z = n := Option.some.inj success
    have small : z.natAbs ≤ 8640000000000000 := by
      by_cases small : z.natAbs ≤ 8640000000000000
      · exact small
      rw [DateParse.clipped,ite_eq_right small] at found
      rw [← found] at valid
      exact False.elim (Bool.false_ne_true valid.1.symm)
    rw [DateParse.clipped,ite_eq_left small] at found
    refine ⟨⟨z,by omega⟩,found.symm,?_,?_⟩
    · change z % 1000 = 0
      unfold z DateParse.undoDisplayedOffset floorSecond
      omega
    · rw [← found] at valid
      exact valid.2
  contradiction

theorem find_hit {xs : List α} {f : α → Option Number}
    (found : xs.findSome? f = some n) : ∃ i, f i = some n := by
  obtain ⟨_,i,_,_,e,_⟩ := List.findSome?_eq_some_iff.mp found
  exact ⟨i,e⟩

theorem correction_hit (sys : System) (name : Number → Option JSString)
    (t : Date.Time) (d : Int) (whole : Date.millisecondFromTime t = 0)
    (miss : DateParse.checkLocal sys name (localUnits sys name t) (floorSecond (t.val+d))
      (printed d) = none) :
    ∃ n, (List.range (count d)).findSome? (fun i =>
      DateParse.checkLocal sys name (localUnits sys name t) (floorSecond (t.val+d))
        (corrected d i)) = some n := by
  let f (i : Nat) := DateParse.checkLocal sys name (localUnits sys name t)
    (floorSecond (t.val+d)) (corrected d i)
  cases eq : (List.range (count d)).findSome? f with
  | some n => exact ⟨n,rfl⟩
  | none =>
    rcases corrections d with same|⟨i,inside,same⟩
    · rw [check_exact _ _ _ whole same] at miss
      contradiction
    have bad := List.findSome?_eq_none_iff.mp eq i inside
    unfold f at bad
    rw [check_exact _ _ _ whole same] at bad
    contradiction

def Precise (sys : System) (t : Date.Time) :=
  parsesAsUTCOffset (systemTimeZoneIdentifier sys) ∨
    floorSecond (printed (delta sys t)) = floorSecond (delta sys t)

theorem search_result (sys : System) (name : Number → Option JSString)
    (t : Date.Time) (whole : Date.millisecondFromTime t = 0) :
    let d := delta sys t
    let us := localUnits sys name t
    let wall := floorSecond (t.val + d)
    ∃ n k, DateParse.displayedLocal sys name us wall (printed d) (decide (d < 0)) = some n ∧
      DateParse.checkLocal sys name us wall k = some n ∧
      (Precise sys t → n = Number.ofInt t.val) := by
  intro d us wall
  let check := DateParse.checkLocal sys name us wall
  unfold DateParse.displayedLocal
  cases offset : parseTimeZoneOffsetString (systemTimeZoneIdentifier sys) with
  | some ns =>
    have eq : d = offsetMilliseconds ns := by simp only [d,delta,localOffsetNanoseconds,offset]
    have hit := check_exact sys name t whole (d := d) (k := offsetMilliseconds ns) (by rw [eq])
    refine ⟨_,_,?_,hit,fun _ => rfl⟩
    simp only [offset]
    exact hit
  | none =>
    simp only [offset]
    cases fast : check (printed d) with
    | some n =>
      refine ⟨n,printed d,?_,fast,?_⟩
      · unfold check at fast
        rw [fast];rfl
      rintro (fixed|same)
      · obtain ⟨_,e⟩ := (offset_exists _).mp fixed
        rw [offset] at e;contradiction
      exact Option.some.inj (fast.symm.trans (check_exact sys name t whole same))
    | none =>
      have bad : ¬ Precise sys t := by
        rintro (fixed|same)
        · obtain ⟨_,e⟩ := (offset_exists _).mp fixed
          rw [offset] at e;contradiction
        nomatch (fast.symm.trans (check_exact sys name t whole same))
      let rules := sys.database.rules (systemTimeZoneIdentifier sys)
      let possible := rules.instants (wall * nanosecondsPerMillisecond)
      let atInstant := fun ns => check (offsetMilliseconds (rules.offset ns))
      have skip := fast
      unfold check at skip
      rw [skip]
      cases prior : possible.findSome? atInstant with
      | some n =>
        obtain ⟨i,hit⟩ := find_hit prior
        refine ⟨n,_,?_,hit,fun h => False.elim (bad h)⟩
        rfl
      | none =>
        obtain ⟨n,last⟩ := correction_hit sys name t d whole fast
        obtain ⟨i,hit⟩ := find_hit last
        refine ⟨n,_,?_,hit,fun h => False.elim (bad h)⟩
        simp only [decide_eq_true_eq]
        exact last

end Ecma262.ValueDomain.DateAudit.Roundtrip
