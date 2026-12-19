module

public import Ecma262.Runtime.Core

@[expose] public section

namespace Ecma262.Runtime.HostLayer

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {α : Type} {δ : Dispatch} {h f : Heap} {out : Outcome α} {cmd : Command α}

/-- The individual hooks vary in which completions they permit.
For hooks that must return normally, check the stronger property. -/
def Response : {α : Type} → Command α → Outcome α → Prop
  | _, .ensureCompile _, r
  | _, .hostEnsure _, r
  | _, .resizeBuffer .., r
  | _, .growBuffer .., r => Host.normalOrThrow r = true
  | _, .sourceAvailable _, r
  | _, .codeForEval _, r
  | _, .makeJobCallback _, r
  | _, .enterJobCallback .., r
  | _, .leaveJobCallback .., r
  | _, .enqueuePromise .., r
  | _, .trackRejection .., r
  | _, .enqueueWaitTimeout .., r
  | _, .hostLoadImportedModule .., r
  | _, .getImportMetaProperties _, r
  | _, .finalizeImportMeta .., r
  | _, .supportedAttributes, r => r.isOk = true
  | _, _, _ => True

theorem buffer {r : Outcome Bool} (ok : BufferHook.completion r) : Host.normalOrThrow r = true := by
  rcases r with (_|_|_)|_ <;> first | rfl | contradiction

theorem response (step : Executes δ h cmd f out) : Response cmd out := by
  cases step <;> first | exact True.intro | rfl | assumption | skip
  case resizeBuffer run allowed => exact buffer allowed.allowed
  case growBuffer run allowed =>
    cases allowed with
    | fallback | rangeError => rfl
    | observed _ _ _ _ kind _ =>
      rcases kind with rfl|⟨_,_,admitted⟩
      · rfl
      · exact buffer admitted

theorem issue_iff : Runs δ h (Program.issue cmd) f out ↔ Executes δ h cmd f out := by
  constructor
  · intro run
    cases run with
    | step command tail => cases tail; exact command
  · exact fun step => .step step .done

theorem issue (run : Runs δ h (Program.issue cmd) f out) : Response cmd out :=
  response (issue_iff.mp run)

end Ecma262.Runtime.HostLayer
