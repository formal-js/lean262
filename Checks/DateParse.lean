import Ecma262.Runtime.DateParse
namespace Checks.DateParse
open Ecma262 Ecma262.Runtime Ecma262.Runtime.DateParse

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def iso (s : JSString) := readISO (s.val.map Fin.val)
def time (s : JSString) := (iso s).bind Fields.wall

theorem date_only : iso (lit "1970") = some {year := 1970} := by decide +kernel

theorem local_form : iso (lit "1970T00:00") = some {year := 1970,offset := none} := by decide +kernel

theorem start_of_epoch : time (lit "1970-01-01T00:00:00.000Z") = some 0 := by decide +kernel

theorem alternate_midnight :
    time (lit "1995-02-04T24:00") = time (lit "1995-02-05T00:00") := by decide +kernel

theorem expanded_min : time (lit "-271821-04-20T00:00:00Z") = some (-8640000000000000) :=
  by decide +kernel

theorem expanded_max : time (lit "+275760-09-13T00:00:00.000Z") = some 8640000000000000 :=
  by decide +kernel

theorem negative_zero_year : time (lit "-000000-01-01") = none := by decide +kernel

theorem not_midnight : time (lit "2000-01-01T24:00:00.001Z") = none := by decide +kernel

theorem numeric_offset :
    iso (lit "1970-01-01T01:30+01:30") =
      some {year := 1970,hour := 1,minute := 30,offset := some 5400000} := by decide +kernel

theorem no_fallback_out_of_range (r : Realm) :
    DateParse.parse r (lit "+275760-09-13T00:00:00.001Z") = .nan := by
  have h : iso (lit "+275760-09-13T00:00:00.001Z") =
      some {year := 275760,month := 9,day := 13,ms := 1} := by decide +kernel
  unfold iso at h
  unfold DateParse.parse
  rw [h]
  rfl

theorem clock_read (clock : Nat → Date.Time) (h : Heap) (δ : Dispatch)
    (provided : δ.host.clock = some clock) :
    Runs δ h dateNow {h with timeReads := h.timeReads + 1}
      (.ok (.ofInt (clock h.timeReads).val)) :=
  .step (.now provided) .done

theorem date_copy_skips_conversion (r : Realm) (h : Heap) (δ : Dispatch)
    (o : ObjectId) (c : Cell) (live : h.objects o = some c) (held : c.dateValue = some tv) :
    Runs δ h (singleDateValue r (.object o)) h (.ok tv) := by
  refine .step (.read live) ?_
  simp only [Program.bind,held]
  exact .done

end Checks.DateParse
