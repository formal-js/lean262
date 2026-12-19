import Ecma262.Runtime.ZipAudit

namespace Checks.ZipAudit
open Ecma262 Runtime ZipAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {δ : Dispatch} {h a b c d : Heap} {r : Realm} {obj method result : ObjectId}
    {it first second third outer : IteratorRecord} {v x y z : Value} {cell : Cell}

/-- The mode getter is the last options read for strict and shortest. -/
theorem strict (read : Runs δ h (get obj (key "mode")) a (.ok (.string (lit "strict")))) :
    Runs δ h (Zip.options r (.object obj)) a (.ok (.strict,none)) := by
  rw [options]
  exact Runs.bind_normal .done (Runs.bind_normal read .done)

theorem shortest (read : Runs δ h (get obj (key "mode")) a (.ok .undefined)) :
    Runs δ h (Zip.options r (.object obj)) a (.ok (.shortest,none)) := by
  rw [options]
  exact Runs.bind_normal .done (Runs.bind_normal read .done)

theorem bad_padding
    (mode : Runs δ h (get obj (key "mode")) a (.ok (.string (lit "longest"))))
    (pad : Runs δ a (get obj (key "padding")) b (.ok .null)) :
    Runs δ h (Zip.options r (.object obj)) b (.error (.fault .typeError)) := by
  rw [options]
  apply Runs.bind_normal mode
  exact Runs.bind_normal pad .done

/-- Even at arity zero, an explicitly supplied padding iterable has
its iterator acquired and closed, with no call to next. -/
theorem no_inputs (open' : Runs δ h (getSyncIterator r (.object obj)) a (.ok it))
    (closed : Runs δ a (it.close r (.ok ())) b (.ok ())) :
    Runs δ h (Zip.padding r [] obj) b (.ok []) := by
  rw [ZipAudit.padding]
  apply Runs.bind_normal (guard_normal.mpr open')
  exact Runs.bind_normal (guard_normal.mpr closed) .done

theorem short_padding
    (one : Runs δ h (it.takeValue r) a (.ok (some v)))
    (last : Runs δ a (it.takeValue r) b (.ok none)) :
    Runs δ h (fill r [first,second,third] it 3) b (.ok [v,.undefined,.undefined]) := by
  rw [fill]
  apply Runs.bind_normal (guard_normal.mpr one)
  refine Runs.bind_normal (a := [Value.undefined,.undefined]) ?_ .done
  rw [fill]
  exact Runs.bind_normal (guard_normal.mpr last) .done

/-- In a failing flatten operation the acquired records are closed in
reverse order, then the outer iterator. Getters that all throw cannot
replace the incoming TypeError for a primitive component. -/
theorem bad_member (take : Runs δ h (outer.takeValue r) a (.ok (some .null)))
    (free : a.objects obj = none)
    (right : Runs δ (a.set obj (typeError r)) (closing r second) b (.error (.thrown x)))
    (left : Runs δ b (closing r first) c (.error (.thrown y)))
    (source : Runs δ c (closing r outer) d (.error (.thrown z))) :
    Runs δ h (acquire r outer [first,second]) d (.error (.thrown (.object obj))) := by
  apply (acquire_error outer).mpr
  exact .inr ⟨a,_,take,a,.fault .typeError,_,.done,
    fault_trace.mpr ⟨obj,free,.cons right (.cons left (.cons source .nil)),rfl⟩⟩

/-- A failed second step closes the third iterator before the first.
The failing second occurrence is *not* closed. -/
theorem middle_failure (mode : ZipMode) (keys : Option (List Key)) (pads : List Value)
    (one : Runs δ h (first.stepValue r) a (.ok (first,.ok (some v))))
    (bad : Runs δ a (second.stepValue r) b (.ok (second.finish,.error (.thrown x))))
    (last : Runs δ b (closing r third) c (.error (.thrown y)))
    (head : Runs δ c (closing r first) d (.error (.thrown z))) :
    Runs δ h (Zip.step r ⟨[some first,some second,some third],mode,pads,keys⟩) d
      (.error (.thrown x)) := by
  rw [ZipAudit.step]
  change Runs δ h (scan _ _ [] [] [some first,some second,some third]) d _
  rw [scan]
  apply Runs.bind_normal one
  simp only [scan]
  apply Runs.bind_normal bad
  apply (close_iff [first,third] (.error (.thrown x))).mpr
  exact ⟨_,thrown_trace.mpr ⟨.cons last (.cons head .nil),rfl⟩⟩

/-- Shortest starts cleanup with a normal return. Here the first
throwing close takes precedence while all later effects still happen. -/
theorem shortest_failure
    (done : Runs δ h (first.stepValue r) a (.ok (first.finish,.ok none)))
    (last : Runs δ a (closing r third) b (.error (.thrown y)))
    (head : Runs δ b (closing r second) c (.error (.thrown z))) :
    Runs δ h (Zip.step r ⟨[some first,some second,some third],.shortest,[],none⟩) c
      (.error (.thrown y)) := by
  rw [ZipAudit.step]
  apply Runs.bind_normal done
  exact (close_iff [second,third] (.ok none)).mpr ⟨_,
    .cons (q := .ok none) ⟨rfl,rfl⟩ last ((thrown_trace (v := y)).mpr ⟨.cons head .nil,rfl⟩)⟩

/-- Two acquired records can contain the same iterator and next
method. Only the exhausted occurrence becomes a padding slot. -/
theorem repeated
    (ended : Runs δ h (it.stepValue r) a (.ok (it.finish,.ok none)))
    (item : Runs δ a (it.stepValue r) b (.ok (it,.ok (some y))))
    (out : Runs δ b (Zip.finishResults r none [x,y]) c (.ok z)) :
    Runs δ h (Zip.step r ⟨[some it,some it],.longest,[x,v],none⟩) c
      (.ok (some (z,⟨[none,some it],.longest,[x,v],none⟩))) := by
  rw [ZipAudit.step]
  apply Runs.bind_normal ended
  apply Runs.bind_normal (a := x) (h' := a)
  · exact .step .resolve .done
  apply Runs.bind_normal item
  exact Runs.bind_normal out .done

/-- If a strict probe's done getter throws, only the still unprobed
tail is closed. The thrown value dominates cleanup. -/
theorem failed_probe
    (found : h.objects method = some cell) (callable : cell.callable)
    (next : Executes δ h (.invoke method (.call (.object obj) [])) a (.ok (.object result)))
    (bad : Executes δ a (.invoke result (.get (key "done") (.object result))) b (.error (.thrown x)))
    (close : Runs δ b (closing r third) c (.error (.thrown y))) :
    Runs δ h (Zip.strictTail r [⟨obj,.object method,false⟩,third]) c (.error (.thrown x)) := by
  have failed : Runs δ h (probe r ⟨obj,.object method,false⟩) b (.ok (.error (.thrown x))) := by
    refine .step (.read found) ?_
    simp only [Program.bind,callable]
    exact .step next (.step bad .done)
  apply (strict_iff _).mpr
  exact .failed (its := [third]) failed (thrown_trace.mpr ⟨.cons close .nil,rfl⟩)

/-- The first key contributes no iterator if its value is undefined.
A later key can still select a record. Neither key needs to be a string. -/
theorem keyed_skip {k l : Key} {desc : Option Property} {f : Heap}
    (enumerable : desc.any Property.enumerable = true)
    (desc1 : Runs δ h (invoke obj (.own k)) a (.ok desc))
    (missing : Runs δ a (get obj k) b (.ok .undefined))
    (desc2 : Runs δ b (invoke obj (.own l)) c (.ok desc))
    (member : Runs δ c (get obj l) d (.ok (.object method)))
    (flatten : Runs δ d (getIteratorFlattenable r (.object method) false) f (.ok it)) :
    Runs δ h (select r obj [] [] [k,l]) f (.ok ([l],[it])) := by
  refine undefined_member desc1 enumerable missing ?_
  rw [select]
  apply Runs.bind_normal (guard_normal.mpr desc2)
  rw [ite_eq_left enumerable]
  apply Runs.bind_normal (guard_normal.mpr member)
  exact Runs.bind_normal (guard_normal.mpr flatten) .done

/-- A throwing second padding property closes *all* selected iterators,
including the ones whose padding property has not yet been read. -/
theorem keyed_padding_failure {i j k : Key} {f : Heap}
    (firstPad : Runs δ h (get obj i) a (.ok v))
    (fail : Runs δ a (get obj j) b (.error (.thrown x)))
    (last : Runs δ b (closing r third) c (.error (.thrown y)))
    (middle : Runs δ c (closing r second) d (.ok none))
    (head : Runs δ d (closing r first) f (.error (.thrown z))) :
    Runs δ h (padKeys r obj [first,second,third] [] [i,j,k]) f (.error (.thrown x)) := by
  rw [padKeys]
  apply Runs.bind_normal (guard_normal.mpr firstPad)
  rw [padKeys]
  apply Runs.bind_abrupt
  apply guard_error.mpr
  exact ⟨b,_,_,fail,thrown_trace.mpr ⟨.cons last (.cons middle (.cons head .nil)),rfl⟩⟩

/-- When the first close returns a primitive, the next return getter
runs after the new TypeError has been installed. Its own throw loses. -/
theorem nonobject_during_close
    (bad : Runs δ h (closing r second) a (.ok (some .null)))
    (free : a.objects obj = none)
    (next : Runs δ (a.set obj (typeError r)) (closing r first) b (.error (.thrown z))) :
    Runs δ h (iteratorCloseAll r [first,second] (.ok ())) b
      (.error (.thrown (.object obj))) := by
  apply (close_iff [first,second] _).mpr
  exact ⟨_,.cons (q := .ok ()) ⟨rfl,rfl⟩ bad
    ((fault_trace (err := .typeError)).mpr ⟨_,free,.cons next .nil,rfl⟩)⟩

theorem empty_pending {err : Fault} (free : h.objects obj = none) :
    Runs δ h (iteratorCloseAll (α := Unit) r [] (.error (.fault err)))
      (h.set obj (errorCell (r.errorProto (.native err)))) (.error (.thrown (.object obj))) := by
  exact (close_iff [] _).mpr ⟨[],fault_trace.mpr ⟨obj,free,.nil,rfl⟩⟩

end Checks.ZipAudit
