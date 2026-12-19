import Ecma262.Runtime.ZipAudit.Close

namespace Checks.IteratorHelper
open Ecma262 Ecma262.Runtime
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {δ : Dispatch} {h h₁ h₂ h₃ : Heap} {obj f result : ObjectId} {c : Cell} (r : Realm)

theorem reentrant (closing : Bool) (found : h.objects obj = some c)
    (busy : c.helper = some ⟨saved,origin,.executing⟩) :
    Runs δ h (iteratorHelper r (.object obj) closing) h (.error (.fault .typeError)) := by
  refine .step (.read found) ?_
  simp only [Program.bind,busy]
  exact .done

/-- The inner getter runs first. Either getter can produce a local
fault, which acquires an object before the next observable step. -/
theorem close_both (outer inner : IteratorRecord) (first second : Abrupt)
    {m final : Heap} {pending out : Outcome (Option (ObjectId × HelperState))}
    (a : Executes δ h (.invoke inner.iterator (.get (key "return") (.object inner.iterator)))
      h₁ (.error first))
    (start : ZipAudit.Prepared r h₁ (.error first) m pending)
    (b : Executes δ m (.invoke outer.iterator (.get (key "return") (.object outer.iterator)))
      h₂ (.error second))
    (finish : ZipAudit.Prepared r h₂ (IteratorRecord.closeDecision pending (.error second)) final out) :
    Runs δ h (runHelperClosure r (.lazy (.flatMap outer fn counter (some inner))) true) final out := by
  apply (ZipAudit.close_iff [outer,inner] (.ok none)).mpr
  refine ⟨[.error first,.error second],.cons (q := .ok none) ⟨rfl,rfl⟩
    (.step a .done) (.cons ?_ (.step b .done) (.nil finish))⟩
  exact start

theorem first_fault (outer inner : IteratorRecord) (err : Fault) (second : Abrupt)
    (a : Executes δ h (.invoke inner.iterator (.get (key "return") (.object inner.iterator)))
      h₁ (.error (.fault err)))
    (free : h₁.objects obj = none)
    (b : Executes δ (h₁.set obj (errorCell (r.errorProto (.native err))))
      (.invoke outer.iterator (.get (key "return") (.object outer.iterator))) h₂ (.error second)) :
    Runs δ h (runHelperClosure r (.lazy (.flatMap outer fn counter (some inner))) true)
      h₂ (.error (.thrown (.object obj))) :=
  close_both r outer inner _ _ (pending := .error (.thrown (.object obj)))
    a ⟨obj,free,rfl,rfl⟩ b ⟨rfl,rfl⟩

theorem zip_empty (mode : ZipMode) (pads : List Value) (keys : Option (List Key)) :
    Zip.step r ⟨[],mode,pads,keys⟩ = .done none := rfl

theorem non_object_before_options (keyed : Bool) (opts : Value) :
    Zip.start r keyed .null opts = .raise .typeError := rfl

theorem longest_ends_without_padding_row (pad : Value)
    (found : h.objects f = some c) (callable : c.callable)
    (next : Executes δ h (.invoke f (.call (.object obj) [])) h₁ (.ok (.object result)))
    (done : Executes δ h₁ (.invoke result (.get (key "done") (.object result))) h₂ (.ok (.boolean true))) :
    Runs δ h (Zip.step r ⟨[none,some ⟨obj,.object f,false⟩],.longest,[pad,pad],none⟩) h₂ (.ok none) := by
  refine .step .resolve (.step (.read found) ?_)
  simp only [Program.bind,callable]
  exact .step next (.step done .done)

/-- A non-done result from the second input causes a length mismatch.
The only property accessed on the result is done. Even a throwing return
getter on that second input cannot replace the freshly allocated TypeError. -/
theorem strict_does_not_get_value (found : h.objects f = some c) (callable : c.callable)
    (next : Executes δ h (.invoke f (.call (.object obj) [])) h₁ (.ok (.object result)))
    (done : Executes δ h₁ (.invoke result (.get (key "done") (.object result))) h₂ (.ok (.boolean false)))
    (fresh : h₂.objects err = none)
    (close : Executes δ (h₂.set err (errorCell (r.errorProto (.native .typeError))))
      (.invoke obj (.get (key "return") (.object obj))) h₃ (.error other)) :
    Runs δ h (Zip.strictTail r [⟨obj,.object f,false⟩]) h₃ (.error (.thrown (.object err))) := by
  refine .step (.read found) ?_
  simp only [Program.bind,callable]
  refine .step next (.step done ?_)
  refine .step (.alloc (c := errorCell (r.errorProto (.native .typeError))) fresh) ?_
  exact .step close .done

end Checks.IteratorHelper
