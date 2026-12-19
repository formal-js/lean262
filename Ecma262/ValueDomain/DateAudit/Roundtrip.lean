module

public import Ecma262.ValueDomain.DateAudit.Roundtrip.Local
public import Ecma262.Runtime.Laws

@[expose] public section

/-!
Date.parse round trips (draft lines 34874–34889). These statements run
the built-in algorithms on an actual Date receiver and pass the string
to Date.parse. The ISO result holds for all instants. The English forms
discard milliseconds. A local spelling can additionally identify multiple
whole seconds when a transition changes only the sub-minute part of the
offset and preserves the zone label.
-/

namespace Ecma262.ValueDomain.DateAudit.Roundtrip
open Ecma262.Runtime Ecma262.Runtime.DateFn Date

theorem receiver (δ : Dispatch) (h : Heap) {o : ObjectId} {c : Cell} {tv : Number}
    (live : h.objects o = some c) (slot : c.dateValue = some tv) :
    Runs δ h (requireDate (.object o)) h (.ok (o,tv)) := by
  refine .step (.read live) ?_
  simp only [Program.bind,slot]
  exact .done

section
variable {δ : Dispatch} {h : Heap} (r : Realm) {tv : Number} {out : Outcome Value}
  {o : ObjectId} {c : Cell} (live : h.objects o = some c) (slot : c.dateValue = some tv)
include live slot

theorem iso_lift (run : Runs δ h (toISOString tv) h out) :
    Runs δ h (dateMethod r .toISOString (.object o) []) h out :=
  Runs.bind_normal (receiver δ h live slot) run

theorem utc_lift (run : Runs δ h (toUTCString tv) h out) :
    Runs δ h (dateMethod r .toUTCString (.object o) []) h out :=
  Runs.bind_normal (receiver δ h live slot) run

theorem value_lift (δ : Dispatch) :
    Runs δ h (dateMethod r .valueOf (.object o) []) h (.ok (.number tv)) :=
  Runs.bind_normal (receiver δ h live slot) .done

end

variable (δ : Dispatch) (h : Heap) (r : Realm) (t : Time) {o : ObjectId} {c : Cell}
  (live : h.objects o = some c) (slot : c.dateValue = some (Number.ofInt t.val))

include live slot in
theorem valueOf :
    Runs δ h (dateMethod r .valueOf (.object o) []) h (.ok (.number (.ofInt t.val))) := by
  exact value_lift r live slot δ

theorem parse_string {s : JSString} {n : Number} (parsed : DateParse.parse r s = n) :
    Runs δ h (dateParse r (.string s)) h (.ok (.number n)) := by
  subst n
  exact .done

include live slot in
theorem iso :
    ∃ s : JSString,
      Runs δ h (dateMethod r .toISOString (.object o) []) h (.ok (.string s)) ∧
      Runs δ h (dateParse r (.string s)) h (.ok (.number (.ofInt t.val))) := by
  obtain ⟨s,run,spell⟩ := iso_runs δ h t
  refine ⟨s,?_,parse_string δ h r (iso_roundtrip r t spell)⟩
  exact iso_lift r live slot run

include live slot in
theorem utc (whole : millisecondFromTime t = 0) :
    ∃ s : JSString,
      Runs δ h (dateMethod r .toUTCString (.object o) []) h (.ok (.string s)) ∧
      Runs δ h (dateParse r (.string s)) h (.ok (.number (.ofInt t.val))) := by
  obtain ⟨s,run,spell⟩ := utc_runs δ h t
  refine ⟨s,?_,parse_string δ h r (utc_roundtrip r t whole spell)⟩
  exact utc_lift r live slot run

include live slot in
theorem localString (whole : millisecondFromTime t = 0)
    (small : (delta r.timeZone t).natAbs < 86400000)
    (ok : Precise r.timeZone t ∨ Unambiguous r t)
    (fits : (localUnits r.timeZone r.timeZoneName t).length < 2^53) :
    ∃ s : JSString,
      Runs δ h (localDateMethod r .toString (.object o) []) h (.ok (.string s)) ∧
      Runs δ h (dateParse r (.string s)) h (.ok (.number (.ofInt t.val))) := by
  obtain ⟨s,run,spell⟩ := local_runs δ h r t fits
  refine ⟨s,?_,parse_string δ h r (local_roundtrip r t whole small ok spell)⟩
  exact Runs.bind_normal (receiver δ h live slot) (Runs.bind_normal run .done)


def ParsesBack (δ : Dispatch) (h : Heap) (r : Realm) (t : Time) (formatter : Program Value) :=
  ∃ s : JSString, Runs δ h formatter h (.ok (.string s)) ∧
      Runs δ h (dateParse r (.string s)) h (.ok (.number (.ofInt t.val)))

include live slot in
theorem expressions (whole : millisecondFromTime t = 0)
    (small : (delta r.timeZone t).natAbs < 86400000)
    (ok : Precise r.timeZone t ∨ Unambiguous r t)
    (short : ∀ s, r.timeZoneName (.ofInt t.val) = some s → s.val.length + 39 < 2^53) :
    Runs δ h (dateMethod r .valueOf (.object o) []) h (.ok (.number (.ofInt t.val))) ∧
    ParsesBack δ h r t (localDateMethod r .toString (.object o) []) ∧
    ParsesBack δ h r t (dateMethod r .toUTCString (.object o) []) ∧
    ParsesBack δ h r t (dateMethod r .toISOString (.object o) []) :=
  ⟨valueOf δ h r t live slot,
   localString δ h r t live slot whole small ok (local_fits _ _ _ small short),
   utc δ h r t live slot whole,iso δ h r t live slot⟩

/-- Distinct times with identical output cannot both be recovered by
any deterministic parser, independently of the parser's heuristics. -/
theorem irrecoverable (sys : TimeZone.System) (name : Number → Option JSString)
    (x y : Time) (ne : x ≠ y) (eq : localUnits sys name x = localUnits sys name y)
    (parse : Units → Number) :
    ¬ (parse (localUnits sys name x) = .ofInt x.val ∧
       parse (localUnits sys name y) = .ofInt y.val) := by
  rintro ⟨a,b⟩
  rw [eq] at a
  have h := congrArg timeValue (a.symm.trans b)
  rw [decode,decode,Option.some.injEq] at h
  exact ne h

end Ecma262.ValueDomain.DateAudit.Roundtrip
