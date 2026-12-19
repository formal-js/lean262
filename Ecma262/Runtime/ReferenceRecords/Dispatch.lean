module

public import Ecma262.Runtime.ReferenceRecords.Super

@[expose] public section

namespace Ecma262.Runtime.ReferenceRecords

variable {δ : Dispatch} {r : Realm} {h final : Heap} {fn : ObjectId} {c : Cell}

theorem object_at (found : h.objects fn = some c) {next : Cell → Effect α} :
    followed (objectSlot fn) next h final out ↔ next c h final out := by
  simp [followed,objectSlot,found]
  exact ⟨fun ⟨_,_,⟨rfl,rfl⟩,proof⟩ => proof,fun proof => ⟨_,_,⟨rfl,rfl⟩,proof⟩⟩

theorem callable_at (found : h.objects fn = some c) {next : Bool → Effect α} :
    followed (slot Cell.callable (.object fn)) next h final out ↔ next c.callable h final out := by
  have eq : slot Cell.callable (.object fn) h = success c.callable h := by
    funext m res
    exact propext (object_at found)
  simp only [followed,eq]
  exact Iff.of_eq (congrFun (congrFun (congrFun (followed_success c.callable next) h) final) out)

def caller (tail : Bool) (h : Heap) : Heap :=
  if tail then {h with contexts := releaseTop h.contexts} else h

theorem releaseFrame_iff (tail : Bool) (next : Effect α) :
    followed (if tail then releaseFrame else success ()) (fun _ => next) h final out ↔
      next (caller tail h) final out := by
  cases tail <;> simp [followed,releaseFrame,success,caller]

/-- Both the callability test and the Call operation use the callable
object as it exists *after* evaluating arguments. The repeated check in
Call observes the very same object cell even in tail position. -/
theorem dispatch_at (found : h.objects fn = some c) (tail : Bool)
    (recv : Value) (args : List Value) :
    followed (slot Cell.callable (.object fn)) (fun ok =>
      if ok then followed (if tail then releaseFrame else success ()) fun _ =>
        dispatchCall δ (.object fn) recv args
      else failure .typeError) h final out ↔
    (if c.callable then method δ fn (.call recv args) (caller tail h) final out
     else failure .typeError h final out) := by
  rw [callable_at found]
  cases test : c.callable
  · rfl
  have preserved : (caller tail h).objects fn = some c := by
    cases tail <;> exact found
  simp only [ite_true,releaseFrame_iff,dispatchCall,object_at preserved,test]

/-- Necessary and sufficient successful method-call steps, including
the actual receiver, argument effects and dispatch stack. -/
theorem call_property_iff :
    Runs δ h (evaluateCall (.object fn) (property base raw recv strict) args tail) final
        (.ok value) ↔
    ∃ mid actual cell, Runs δ h args mid (.ok actual) ∧ mid.objects fn = some cell ∧
      cell.callable = true ∧
      method δ fn (.call (recv.getD base) actual) (caller tail mid) final (.ok value) := by
  change run δ _ _ _ _ ↔ _
  rw [run_evaluateCall]
  simp only [property,receiver,followed_success]
  rw [followed_ok]
  constructor
  · rintro ⟨mid,actual,eval,after⟩
    have entry : ∃ cell, mid.objects fn = some cell := by
      obtain ⟨_,_,check,_⟩ := followed_ok.mp after
      obtain ⟨_,_,⟨cell,found,_,_⟩,_⟩ := followed_ok.mp check
      exact ⟨_,found⟩
    obtain ⟨cell,found⟩ := entry
    have step := (dispatch_at (δ := δ) found tail (recv.getD base) actual).mp after
    cases ok : cell.callable
    · simp [ok,failure] at step
    · exact ⟨mid,actual,cell,eval,found,ok,by simpa only [ok,ite_true] using step⟩
  · rintro ⟨mid,actual,cell,eval,found,ok,step⟩
    refine ⟨mid,actual,eval,?_⟩
    apply (dispatch_at found tail (recv.getD base) actual).mpr
    simp only [ok,ite_true]; exact step

end Ecma262.Runtime.ReferenceRecords
