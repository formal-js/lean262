module

public import Ecma262.Runtime.HostLayer.Boundary
public import Ecma262.Runtime.JobCallback.Laws

@[expose] public section

namespace Ecma262.Runtime.HostLayer
set_option maxRecDepth 8192

/-- A host-supplied program can use the full runtime internally. A pending
generator return cannot be passed back at a host hook boundary. An invalid
choice has no derivation, and creates no catchable JavaScript error. -/
def checked (p : Program α) : Program α := do
  let result ← p.capture
  if Host.normalOrThrow result then .endWith result else required none

variable {δ : Dispatch} {h f : Heap} {out : Outcome α} {p : Program α}

theorem impossible : ¬ Runs δ h (required none) f out := Runs.not_required

theorem checked_iff :
    Runs δ h (checked p) f out ↔ Runs δ h p f out ∧ Host.normalOrThrow out = true := by
  change Runs δ h (Program.bind p.capture (fun r =>
    if Host.normalOrThrow r then .endWith r else required none)) f out ↔ _
  rw [Conventions.steps_iff]
  constructor
  · rintro ⟨_,_,exec,rest⟩
    obtain ⟨r,rfl,run⟩ := JobCallback.uncapture exec
    simp only [Conventions.continueWith] at rest
    split at rest
    · cases rest; exact ⟨run,by assumption⟩
    · exact False.elim (impossible rest)
  · rintro ⟨run,valid⟩
    refine ⟨f,.ok out,run.capture,?_⟩
    simp only [Conventions.continueWith,valid,ite_true]
    exact .done

theorem checked_ok (r : Runs δ h p f (.ok x)) : Runs δ h (checked p) f (.ok x) :=
  checked_iff.mpr ⟨r,rfl⟩

end Ecma262.Runtime.HostLayer
