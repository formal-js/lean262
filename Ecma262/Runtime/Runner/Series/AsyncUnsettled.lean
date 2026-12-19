module

public import Ecma262.Runtime.Runner.Series.Unsettled
public import Ecma262.Runtime.Runner.Series.Async

@[expose] public section

namespace Ecma262.Runtime.Runner.Series.Async
open ScriptJobs

/-- Refine an asynchronous report. A test that printed the completion
message exactly once can still leave rejected Promises without handlers.
HostPromiseRejectionTracker only notifies the host, so this differs from
an uncaught exception. Any other remaining work is reported as other. -/
def explain {rel : Heap → Outcome Result → Prop} : Search rel → Cause
  | .ok ⟨h,.ok (.output first second),_,_⟩ =>
    if first = .string marker ∧ second = .undefined then cause h else .other
  | _ => .other

variable {rel : Heap → Outcome Result → Prop} {s : Search rel}

/-- An unhandled report comes from an actual run that printed exactly the
completion message, after which the only unsettled state is rejections. -/
theorem completed_unhandled (seen : explain s = .unhandled) :
    ∃ h, rel h (.ok (.output (.string marker) .undefined)) ∧ cause h = .unhandled := by
  unfold explain at seen
  split at seen
  · rename_i h first second _ trace
    split at seen
    · rename_i both
      obtain ⟨rfl,rfl⟩ := both
      exact ⟨h,trace,seen⟩
    · contradiction
  · contradiction

/-- Such a run is never classified as completed, because completion
requires balanced rejection notifications. -/
theorem unhandled_not_completed (seen : explain s = .unhandled) : classify s = .pending := by
  unfold explain at seen
  split at seen
  · rename_i h first second _ trace
    split at seen
    · rename_i both
      obtain ⟨rfl,rfl⟩ := both
      have unsettled : Rejections.settled h = false := by
        apply Bool.eq_false_iff.mpr
        intro ok
        obtain ⟨quiet,balanced⟩ := Rejections.settled_iff.mp ok
        have all := synchronous_iff.mp quiet
        have graph : h.loadRequests = [] := all.2.2.2.2.2.1
        have dynamic : h.dynamicRequests = [] := all.2.2.2.2.1
        rw [cause] at seen
        simp [graph,dynamic,Rejections.empty_iff.mpr balanced] at seen
      simp [classify,marker,unsettled]
    · contradiction
  · contradiction

end Ecma262.Runtime.Runner.Series.Async
