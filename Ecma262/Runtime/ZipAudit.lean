module

public import Ecma262.Runtime.Builtins
public import Ecma262.Runtime.ZipAudit.Collection

@[expose] public section

/-!
The entry points perform option validation, acquisition and padding
before allocation. IteratorZip resumes by scanning occurrences in
ascending order. The structure of the program preserves abrupt exits,
so the scan equivalence also holds inside suspended helpers.
-/

namespace Ecma262.Runtime.ZipAudit
open Zip

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {δ : Dispatch} {h final : Heap} {z : ZipState}

theorem dispatch (fn : ObjectId) (keyed : Bool) (recv : Value)
    (args : List Value) (opts : ScriptSyntax.Options) :
    builtinCall r fn (.iteratorZip keyed) recv args opts =
      Program.bind (prepare r keyed (argument args 0) (argument args 1))
        (fun state => createIteratorHelper r (.zip state)) := start r keyed _ _

theorem reject_iterables (keyed : Bool) (input raw : Value) (bad : input.kind ≠ .object) :
    Zip.start r keyed input raw = .raise .typeError := by
  cases input <;> first | rfl | exact (bad rfl).elim

theorem reject_primitives (v : Value) (bad : v.kind ≠ .object) :
    getIteratorFlattenable r v false = .raise .typeError := by
  cases v <;> first | rfl | exact (bad rfl).elim

/-- Yield of a zip row wraps the result in an iterator result object
and carries the updated open iterator occurrences into the next state. -/
theorem yield_iff {obj : ObjectId} {state : HelperState} (valid : Valid z) :
    Runs δ h (runHelperClosure r (.zip z) false) final (.ok (some (obj,state))) ↔
      ∃ mid value next, Runs δ h (Zip.step r z) mid (.ok (some (value,next))) ∧
        Emitted δ r z mid value next ∧ state = .zip next ∧
        Runs δ mid (createIterResultObject r value false) final (.ok obj) := by
  constructor
  · intro run
    obtain ⟨_,reply,helper,wrap⟩ := normal_iff.mp run
    obtain ⟨mid,answer,row,done⟩ := normal_iff.mp helper
    cases done
    cases answer with
    | none => cases wrap
    | some pair =>
      obtain ⟨value,next⟩ := pair
      obtain ⟨_,_,result,finish⟩ := normal_iff.mp wrap
      cases finish
      exact ⟨_,value,next,row,preserves valid row,rfl,result⟩
  · rintro ⟨mid,value,next,row,_,rfl,result⟩
    refine Runs.bind_normal (Runs.bind_normal row .done) ?_
    exact Runs.bind_normal result .done

theorem done_iff :
    Runs δ h (runHelperClosure r (.zip z) false) final (.ok none) ↔
      Runs δ h (Zip.step r z) final (.ok none) := by
  constructor
  · intro run
    obtain ⟨_,_,helper,wrap⟩ := normal_iff.mp run
    obtain ⟨mid,answer,row,done⟩ := normal_iff.mp helper
    cases done
    cases answer with
    | none => cases wrap; exact row
    | some pair =>
      obtain ⟨_,_,_,last⟩ := normal_iff.mp wrap
      cases last
  · intro row
    exact Runs.bind_normal (Runs.bind_normal row .done) .done

/-- A return resuming a suspended yield visits only the open records.
The remaining set, in occurrence order, is the one saved by the row. -/
theorem return_iff {out : Outcome (Option (ObjectId × HelperState))} :
    Runs δ h (runHelperClosure r (.zip z) true) final out ↔
      ∃ answers, Cleanup δ r h (.ok none) (z.slots.filterMap id).reverse answers final out :=
  close_iff _ _

theorem suspended_start {obj : ObjectId} {cell : Cell} {slots : HelperSlots}
    (slot : cell.helper = some slots) (status : slots.status = .suspendedStart (.zip z))
    (input : h.objects obj = some cell)
    {out : Outcome Value}
    (run : Runs δ h (do
      setHelperState obj slots .completed
      iteratorCloseAll r (z.slots.filterMap id) (.ok ())
      helperDone r) final out) :
    Runs δ h (iteratorHelper r (.object obj) true) final out := by
  refine .step (.read input) ?_
  simp only [Program.bind,slot,status]
  exact run

end Ecma262.Runtime.ZipAudit
