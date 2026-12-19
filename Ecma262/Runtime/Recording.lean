module

public import Ecma262.Runtime.Recording.Steps

@[expose] public section

namespace Ecma262.Runtime.Recording

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

universe u
variable {Event : Type u} {emit : Emitter Event} {δ : Dispatch} {h f : Heap}
  {α : Type} {p : Program α} {cmd : Command α} {out : Outcome α} {log : List Event}

/-- Forgetting the observation always yields an actual operational
derivation, including a possible abrupt outcome. -/
theorem Runs.erase (run : Runs @emit δ h p f out log) : Runtime.Runs δ h p f out := by
  induction run using Runs.rec
    (motive_2 := fun {_ _} h s body f out _ _ => Runtime.Repeats δ h s body f out)
    (motive_3 := fun {_} h p f point resume _ _ => Runtime.Suspends δ h p f point resume)
    (motive_4 := fun h ctx cap p f _ _ => Runtime.AsyncRun δ h ctx cap p f)
    (motive_5 := fun {_} h op f out _ _ => Runtime.Executes δ h op f out)
  case saveGenerator fresh _ tail => exact .saveGenerator fresh tail
  case startAsync _ _ run tail => exact .startAsync run tail
  case done => exact .done
  case step _ _ cmd tail => exact .step cmd tail
  case loop _ _ body tail => exact .loop body tail
  case stop _ run => exact .stop run
  case abrupt _ run => exact .abrupt run
  case more _ _ run tail => exact .more run tail
  case here => exact .here
  case yielded => exact .yielded
  case saveGenerator fresh _ => intro tail; exact .saveGenerator fresh tail
  case step _ _ cmd => intro tail; exact .step cmd tail
  case nested _ _ run tail => exact .nested run tail
  case afterLoop _ _ run tail => exact .afterLoop run tail
  case inLoop _ run => exact .inLoop run
  case nextIteration _ _ run tail => exact .nextIteration run tail
  case finish _ _ run tail => exact .finish run tail
  case wait _ top fresh run => exact .wait run top fresh
  case leaf _ cmd => exact cmd
  case waiter access step => exact .waiter access step
  case resumeNotified _ run => exact .resumeNotified run
  case resumeTimeout _ _ time run => exact .resumeTimeout time run
  case makeJobCallback _ run => exact .makeJobCallback run
  case enterJobCallback _ run => exact .enterJobCallback run
  case leaveJobCallback _ run => exact .leaveJobCallback run
  case generatorFinish found _ run => exact .generatorFinish found run
  case generatorPause found _ stack run => exact .generatorPause found run stack
  case resumeAsync found _ run => exact .resumeAsync found run
  case debugAction _ run => exact .debugAction run
  case ensureCompile _ valid run => exact .ensureCompile run valid
  case directEval defined _ run => exact .directEval defined run
  case resizeBuffer _ allowed run => exact .resizeBuffer run allowed
  case growBuffer _ allowed run => exact .growBuffer run allowed
  case hostEnsure _ consistent valid run => exact .hostEnsure run consistent valid
  case hostLoadImportedModule _ run => exact .hostLoadImportedModule run
  case getImportMetaProperties _ run => exact .getImportMetaProperties run
  case finalizeImportMeta _ run => exact .finalizeImportMeta run
  case syntheticSteps found _ run => exact .syntheticSteps found run
  case invoke cell method _ run => exact .invoke cell method run

/-- Every runtime evaluation admits a recording. Foreign interference,
heap allocation, host steps and the particular continuation at every
suspension are retained. No determinism assumption is required. -/
theorem record (emit : Emitter Event) (run : Runtime.Runs δ h p f out) :
    ∃ log, Runs @emit δ h p f out log := by
  induction run using Runtime.Runs.rec
    (motive_2 := fun {_ _} h s body f out _ => ∃ log, Repeats @emit δ h s body f out log)
    (motive_3 := fun {_} h p f point resume _ => ∃ log, Suspends @emit δ h p f point resume log)
    (motive_4 := fun h ctx cap p f _ => ∃ log, AsyncRun @emit δ h ctx cap p f log)
    (motive_5 := fun {_} h op f out _ => Runtime.Executes δ h op f out →
      ∃ log, Executes @emit δ h op f out log)
  case saveGenerator fresh _ tail => exact ⟨_,.saveGenerator fresh tail.choose_spec⟩
  case startAsync _ _ run tail => exact ⟨_,.startAsync run.choose_spec tail.choose_spec⟩
  case done => exact ⟨_,.done⟩
  case step cmd _ go tail => exact ⟨_,.step (go cmd).choose_spec tail.choose_spec⟩
  case loop _ _ body tail => exact ⟨_,.loop body.choose_spec tail.choose_spec⟩
  case stop _ run => exact ⟨_,.stop run.choose_spec⟩
  case abrupt _ run => exact ⟨_,.abrupt run.choose_spec⟩
  case more _ _ run tail => exact ⟨_,.more run.choose_spec tail.choose_spec⟩
  case here => exact ⟨_,.here⟩
  case yielded => exact ⟨_,.yielded⟩
  case saveGenerator fresh _ => intro tail; exact ⟨_,.saveGenerator fresh tail.choose_spec⟩
  case step cmd _ go => intro tail; exact ⟨_,.step (go cmd).choose_spec tail.choose_spec⟩
  case nested _ _ run tail => exact ⟨_,.nested run.choose_spec tail.choose_spec⟩
  case afterLoop _ _ run tail => exact ⟨_,.afterLoop run.choose_spec tail.choose_spec⟩
  case inLoop _ run => exact ⟨_,.inLoop run.choose_spec⟩
  case nextIteration _ _ run tail => exact ⟨_,.nextIteration run.choose_spec tail.choose_spec⟩
  case finish _ _ run tail => exact ⟨_,.finish run.choose_spec tail.choose_spec⟩
  case wait _ top fresh run => exact ⟨_,.wait run.choose_spec top fresh⟩
  all_goals try exact ⟨_,.leaf rfl (by assumption)⟩
  case waiter access step _ => exact ⟨_,.waiter access step⟩
  case resumeNotified resume run _ => exact ⟨_,.resumeNotified (run resume).choose_spec⟩
  case resumeTimeout time resume clock run _ =>
    exact ⟨_,.resumeTimeout (clock time).choose_spec (run resume).choose_spec⟩
  case makeJobCallback _ run _ => exact ⟨_,.makeJobCallback run.choose_spec⟩
  case enterJobCallback _ run _ => exact ⟨_,.enterJobCallback run.choose_spec⟩
  case leaveJobCallback _ run _ => exact ⟨_,.leaveJobCallback run.choose_spec⟩
  case generatorFinish found _ run _ => exact ⟨_,.generatorFinish found run.choose_spec⟩
  case generatorPause found _ stack run _ => exact ⟨_,.generatorPause found run.choose_spec stack⟩
  case resumeAsync found _ run _ => exact ⟨_,.resumeAsync found run.choose_spec⟩
  case debugAction _ run _ => exact ⟨_,.debugAction run.choose_spec⟩
  case ensureCompile _ valid run _ => exact ⟨_,.ensureCompile run.choose_spec valid⟩
  case directEval defined _ run _ => exact ⟨_,.directEval defined run.choose_spec⟩
  case resizeBuffer _ allowed run _ => exact ⟨_,.resizeBuffer run.choose_spec allowed⟩
  case growBuffer _ allowed run _ => exact ⟨_,.growBuffer run.choose_spec allowed⟩
  case hostEnsure _ consistent valid run _ => exact ⟨_,.hostEnsure run.choose_spec consistent valid⟩
  case hostLoadImportedModule _ run _ => exact ⟨_,.hostLoadImportedModule run.choose_spec⟩
  case getImportMetaProperties _ run _ => exact ⟨_,.getImportMetaProperties run.choose_spec⟩
  case finalizeImportMeta _ run _ => exact ⟨_,.finalizeImportMeta run.choose_spec⟩
  case syntheticSteps found _ run _ => exact ⟨_,.syntheticSteps found run.choose_spec⟩
  case invoke cell method _ run _ => exact ⟨_,.invoke cell method run.choose_spec⟩

theorem Executes.erase (step : Executes @emit δ h cmd f out log) : Runtime.Executes δ h cmd f out := by
  have run : Runs @emit δ h (.step cmd Program.endWith) f out (log ++ []) := .step step .done
  cases run.erase with
  | step actual tail => cases tail; exact actual

theorem record_command (emit : Emitter Event) (step : Runtime.Executes δ h cmd f out) :
    ∃ log, Executes @emit δ h cmd f out log := by
  have run : Runtime.Runs δ h (.step cmd Program.endWith) f out := .step step .done
  obtain ⟨_,recorded⟩ := record @emit run
  cases recorded with
  | step actual tail => cases tail; exact ⟨_,actual⟩

theorem iff (emit : Emitter Event) :
    Runtime.Runs δ h p f out ↔ ∃ log, Runs @emit δ h p f out log :=
  ⟨record @emit,fun ⟨_,go⟩ => go.erase⟩

end Ecma262.Runtime.Recording
