module

public import Ecma262.Runtime.Object

@[expose] public section

namespace Ecma262.Runtime

/-- Browser hosts may associate opaque host data with the function at
registration time. Only the host data comes from the hook. The algorithm
itself always installs the original function identity. -/
def hostMakeJobCallback (browser : Bool) (fn : ObjectId) : Program JobCallback := do
  unless browser do return {callback := fn}
  return ⟨fn,← Program.issue (.makeJobCallback fn)⟩

/-- Browser-specific preparation can retain a token for cleanup. The
runtime performs the actual Call, saves its completion, performs cleanup
even on a throw, and returns the exact saved completion. The default
does not submit any of these requests to the host. -/
def hostCallJobCallback (browser : Bool) (cb : JobCallback) (recv : Value)
    (args : List Value) : Program Value := do
  unless browser do return ← call (.object cb.callback) recv args
  let saved ← Program.issue (.enterJobCallback cb recv args)
  let out ← (call (.object cb.callback) recv args).capture
  Program.issue (.leaveJobCallback cb recv args saved out)
  Program.endWith out

namespace JobCallback
variable {δ : Dispatch} {h h' : Heap}

theorem default_make (fn : ObjectId) :
    hostMakeJobCallback false fn = .done {callback := fn} := rfl

theorem default_call (cb : JobCallback) (recv : Value) (args : List Value) :
    hostCallJobCallback false cb recv args = call (.object cb.callback) recv args := rfl

/-- Inversion of the indexed Executes rules for the three callback
commands. Other command indices carry no callback-specific conclusion. -/
def Response (δ : Dispatch) (h h' : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .makeJobCallback fn, out =>
      ∃ data, out = .ok data ∧ Runs δ h (δ.host.makeJobCallback fn) h' (.ok data)
  | _, .enterJobCallback cb recv args, out =>
      ∃ saved, out = .ok saved ∧ Runs δ h (δ.host.enterJobCallback cb recv args) h' (.ok saved)
  | _, .leaveJobCallback cb recv args saved answer, out =>
      out = .ok () ∧ Runs δ h (δ.host.leaveJobCallback cb recv args saved answer) h' (.ok ())
  | _, _, _ => True

theorem response {cmd : Command α} (exec : Executes δ h cmd h' out) :
    Response δ h h' cmd out := by
  cases exec <;> try exact True.intro
  case makeJobCallback run => exact ⟨_,rfl,run⟩
  case enterJobCallback run => exact ⟨_,rfl,run⟩
  case leaveJobCallback run => exact ⟨rfl,run⟩

theorem browser_make :
    Runs δ h (hostMakeJobCallback true fn) h' out ↔
    ∃ token, Runs δ h (δ.host.makeJobCallback fn) h' (.ok token) ∧
      out = .ok ⟨fn,token⟩ := by
  constructor
  · intro run
    cases run with
    | step cmd tail =>
      obtain ⟨_,rfl,made⟩ := response cmd
      cases tail
      exact ⟨_,made,rfl⟩
  · rintro ⟨_,made,rfl⟩
    exact .step (.makeJobCallback made) .done

theorem preserves_function (run : Runs δ h (hostMakeJobCallback browser fn) h' out) :
    ∃ cb, out = .ok cb ∧ cb.callback = fn := by
  cases browser with
  | false => cases run; exact ⟨_,rfl,rfl⟩
  | true =>
    obtain ⟨_,_,result⟩ := browser_make.mp run
    exact ⟨_,result,rfl⟩

theorem unchanged_make (browser : Bool) (fn : ObjectId)
    (standard : δ.host.makeJobCallback fn = .done none) :
    Runs δ h (hostMakeJobCallback browser fn) h (.ok {callback := fn}) := by
  cases browser with
  | false => exact .done
  | true => exact browser_make.mpr ⟨none,by rw [standard]; exact .done,rfl⟩

end JobCallback
end Ecma262.Runtime
