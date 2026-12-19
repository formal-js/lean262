module

public import Ecma262.ValueDomain.DateAudit.Roundtrip.LocalSearch

@[expose] public section

namespace Ecma262.ValueDomain.DateAudit.Roundtrip
open Ecma262.Runtime Ecma262.Runtime.DateFn TimeZone

/-- The HHMM field is sufficient by itself at a whole-minute offset.
For explicit offset strings the implementation always uses the full offset. -/
theorem precise_minute (sys : System) (t : Date.Time) (whole : delta sys t % 60000 = 0) :
    Precise sys t := by
  right
  have eq : printed (delta sys t) = delta sys t := by
    unfold printed Number.signed
    simp only [decide_eq_true_eq]
    split <;> omega
  rw [eq]

/-- Every whole-second instant whose offset has magnitude below a day
returns to *some* whole-second instant with exactly the same local string.
This includes the offset text and any supplied time-zone label. -/
theorem local_result (r : Realm) {s : JSString} (t : Date.Time)
    (whole : Date.millisecondFromTime t = 0)
    (small : (delta r.timeZone t).natAbs < 86400000)
    (spell : s.val = localUnits r.timeZone r.timeZoneName t) :
    ∃ u : Date.Time, Date.millisecondFromTime u = 0 ∧
      localUnits r.timeZone r.timeZoneName u = localUnits r.timeZone r.timeZoneName t ∧
      DateParse.parse r s = Number.ofInt u.val ∧ (Precise r.timeZone t → u = t) := by
  have noISO : DateParse.readISO (s.val.map Fin.val) = none := by
    rw [spell,localUnits,local_form r.timeZone t _ small,List.append_assoc,english_iso]
  obtain ⟨n,k,hit,checked,exactValue⟩ := search_result r.timeZone r.timeZoneName t whole
  obtain ⟨u,out,h,render⟩ := check_valid (d := delta r.timeZone t) (t := t) (k := k) r.timeZone r.timeZoneName checked
  subst n
  refine ⟨u,h,render,?_,?_⟩
  · rw [DateParse.parse,noISO,displayed_local r t small spell,spell,hit]
  intro h
  have e := congrArg timeValue (exactValue h)
  rwa [decode,decode,Option.some.injEq] at e

def Unambiguous (r : Realm) (t : Date.Time) :=
  ∀ u : Date.Time, Date.millisecondFromTime u = 0 →
    localUnits r.timeZone r.timeZoneName u = localUnits r.timeZone r.timeZoneName t → u = t

/-- Local display recovers the original instant when the displayed
offset suffices or the complete spelling identifies a unique candidate. -/
theorem local_roundtrip (r : Realm) {s : JSString} (t : Date.Time)
    (whole : Date.millisecondFromTime t = 0)
    (small : (delta r.timeZone t).natAbs < 86400000)
    (ok : Precise r.timeZone t ∨ Unambiguous r t)
    (spell : s.val = localUnits r.timeZone r.timeZoneName t) :
    DateParse.parse r s = Number.ofInt t.val := by
  obtain ⟨u,h,same,parsed,exactValue⟩ := local_result r t whole small spell
  rw [parsed,ok.elim exactValue (fun unique => unique u h same)]

theorem local_runs (δ : Dispatch) (h : Heap) (r : Realm) (t : Date.Time)
    (fits : (localUnits r.timeZone r.timeZoneName t).length < 2^53) :
    ∃ s : JSString, Runs δ h (LocalDateFn.toDateString r (.ofInt t.val)) h (.ok s) ∧
      s.val = localUnits r.timeZone r.timeZoneName t := by
  refine ⟨⟨_,fits⟩,?_,rfl⟩
  rw [LocalDateFn.toDateString,not_nan,ite_eq_right (by decide)]
  exact .step (.string fits) .done


theorem local_year {w : Int} (small : w.natAbs ≤ 8640000086400000) :
    (LocalDateFn.parts w).year.natAbs < 1000000 := by
  have h := (yearWitness w).property
  change Date.dayFromYear (yearFromTime w) ≤ day w ∧
    day w < Date.dayFromYear (yearFromTime w + 1) at h
  unfold Date.dayFromYear day at h
  change (yearFromTime w).natAbs < 1000000
  omega

theorem local_length (sys : System) (t : Date.Time) (name : Number → Option JSString)
    (small : (delta sys t).natAbs < 86400000) :
    (localUnits sys name t).length ≤
       36 + (LocalDateFn.zoneName (name (.ofInt t.val))).length := by
  let w := t.val + delta sys t
  have valid := t.property
  have yr := year_fields_length (local_year (w := w) (by unfold w;omega))
  have bd := local_bounded w
  have len := time_length bd
  have hb := bd.1
  have wd := pad_length (by decide) (show (LocalDateFn.parts w).date.toNat < 10^2 by omega)
  obtain ⟨g,a,b,c,x,eq,_,_⟩ := zone_text {year := 0} (delta sys t) small
  rw [localUnits,local_form sys t _ small,eq]
  unfold w at len wd yr
  simp only [localTail,yearTime,timeString,List.length_append,week_length,month_length,len,wd,
    List.length_cons,List.length_nil,show (literalUnits " GMT").length = 4 from rfl]
  omega

theorem local_fits (sys : System) (t : Date.Time) (name : Number → Option JSString)
    (small : (delta sys t).natAbs < 86400000)
    (short : ∀ s, name (.ofInt t.val) = some s → s.val.length + 39 < 2^53) :
    (localUnits sys name t).length < 2^53 := by
  have h := local_length sys t name small
  cases e : name (.ofInt t.val) with
  | none => rw [e] at h;simp [LocalDateFn.zoneName] at h;omega
  | some s =>
    have := short s e
    rw [e] at h
    simp [LocalDateFn.zoneName] at h
    omega

end Ecma262.ValueDomain.DateAudit.Roundtrip
