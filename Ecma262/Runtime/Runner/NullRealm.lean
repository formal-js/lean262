module

public import Ecma262.Runtime.Runner.Realm
public import Ecma262.Runtime.JobSchedule

@[expose] public section

namespace Ecma262.Runtime.Runner
open JobSchedule
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {δ : Dispatch} {h f : Heap} {p : Program α} {out : Outcome α}

/-- Disabling entry to user function code removes derivations. Every
remaining derivation replays with identical commands, continuation,
allocation choices and outcomes on the original dispatch. -/
theorem restoreDispatch (run : Runs (withoutFunctionCode δ) h p f out) :
    Runs δ h p f out := by
  induction run using Runs.rec
    (motive_2 := fun {_ _} h s body f out _ => Repeats δ h s body f out)
    (motive_3 := fun {_} h p f point resume _ => Suspends δ h p f point resume)
    (motive_4 := fun h ctx cap p f _ => AsyncRun δ h ctx cap p f)
    (motive_5 := fun {_} h op f out _ => Executes δ h op f out)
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
  case directEval defined _ _ => cases defined
  case resizeBuffer _ allowed run => exact .resizeBuffer run allowed
  case growBuffer _ allowed run => exact .growBuffer run allowed
  case hostEnsure _ consistent valid run => exact .hostEnsure run consistent valid
  case hostLoadImportedModule _ run => exact .hostLoadImportedModule run
  case getImportMetaProperties _ run => exact .getImportMetaProperties run
  case finalizeImportMeta _ run => exact .finalizeImportMeta run
  case syntheticSteps found _ run => exact .syntheticSteps found run
  case invoke cell method _ run =>
    simp only [withoutFunctionCode] at method
    split at method
    · contradiction
    · exact .invoke cell method run
  case startEnumeration => apply Executes.startEnumeration <;> assumption
  case enumerationChoice => apply Executes.enumerationChoice <;> assumption
  case newPrivateName => apply Executes.newPrivateName <;> assumption
  case generatorKind => apply Executes.generatorKind <;> assumption
  case sortNext => apply Executes.sortNext <;> assumption
  case discardGenerator => apply Executes.discardGenerator <;> assumption
  case claimGeneratorAwait => apply Executes.claimGeneratorAwait <;> assumption
  case escapePattern => apply Executes.escapePattern <;> assumption
  case validLiteral => apply Executes.validLiteral <;> assumption
  case invalidLiteral => apply Executes.invalidLiteral <;> assumption
  case parsePattern => apply Executes.parsePattern <;> assumption
  case matchPattern => apply Executes.matchPattern <;> assumption
  case newTemplateRoot => apply Executes.newTemplateRoot <;> assumption
  case templateObject => apply Executes.templateObject <;> assumption
  case cacheTemplate => apply Executes.cacheTemplate <;> assumption
  case reserveSuspension => apply Executes.reserveSuspension <;> assumption
  case newRecord => apply Executes.newRecord <;> assumption
  case readRecord => apply Executes.readRecord <;> assumption
  case writeRecord => apply Executes.writeRecord <;> assumption
  case enqueuePromise => apply Executes.enqueuePromise <;> assumption
  case trackRejection => apply Executes.trackRejection <;> assumption
  case derefTarget => apply Executes.derefTarget <;> assumption
  case keepAlive => apply Executes.keepAlive <;> assumption
  case clearKept => apply Executes.clearKept <;> assumption
  case chooseCleared => apply Executes.chooseCleared <;> assumption
  case stopCleanup => apply Executes.stopCleanup <;> assumption
  case cleanupError => apply Executes.cleanupError <;> assumption
  case agent => apply Executes.agent <;> assumption
  case agentSignifier => apply Executes.agentSignifier <;> assumption
  case agentCanSuspend => apply Executes.agentCanSuspend <;> assumption
  case waitPadding => apply Executes.waitPadding <;> assumption
  case enqueueWaitTimeout => apply Executes.enqueueWaitTimeout <;> assumption
  case pause => apply Executes.pause <;> assumption
  case canAllocate => apply Executes.canAllocate <;> assumption
  case newSharedBlock => apply Executes.newSharedBlock <;> assumption
  case recordWrite => apply Executes.recordWrite <;> assumption
  case recordRead => apply Executes.recordRead <;> assumption
  case compareExchange => apply Executes.compareExchange <;> assumption
  case recordRMW => apply Executes.recordRMW <;> assumption
  case contexts => apply Executes.contexts <;> assumption
  case replaceContexts => apply Executes.replaceContexts <;> assumption
  case replaceTop => apply Executes.replaceTop <;> assumption
  case virtualNow => apply Executes.virtualNow <;> assumption
  case now => apply Executes.now <;> assumption
  case sourceAvailable => apply Executes.sourceAvailable <;> assumption
  case nativeText => apply Executes.nativeText <;> assumption
  case codeForEval => apply Executes.codeForEval <;> assumption
  case parse => apply Executes.parse <;> assumption
  case supplementalRejected => apply Executes.supplementalRejected <;> assumption
  case parseFailure => apply Executes.parseFailure <;> assumption
  case rejected => apply Executes.rejected <;> assumption
  case random => apply Executes.random <;> assumption
  case newSymbol => apply Executes.newSymbol <;> assumption
  case registry => apply Executes.registry <;> assumption
  case register => apply Executes.register <;> assumption
  case wellKnownNew => apply Executes.wellKnownNew <;> assumption
  case wellKnownShared => apply Executes.wellKnownShared <;> assumption
  case description => apply Executes.description <;> assumption
  case read => apply Executes.read <;> assumption
  case readArray => apply Executes.readArray <;> assumption
  case write => apply Executes.write <;> assumption
  case registerRealm => apply Executes.registerRealm <;> assumption
  case intrinsic => apply Executes.intrinsic <;> assumption
  case alloc => apply Executes.alloc <;> assumption
  case resolve => apply Executes.resolve <;> assumption
  case newModule => apply Executes.newModule <;> assumption
  case readModule => apply Executes.readModule <;> assumption
  case writeModule => apply Executes.writeModule <;> assumption
  case incrementModuleOrder => apply Executes.incrementModuleOrder <;> assumption
  case resolveExport => apply Executes.resolveExport <;> assumption
  case exportedNames => apply Executes.exportedNames <;> assumption
  case moduleNamespace => apply Executes.moduleNamespace <;> assumption
  case cacheNamespace => apply Executes.cacheNamespace <;> assumption
  case newLoadingState => apply Executes.newLoadingState <;> assumption
  case readLoadingState => apply Executes.readLoadingState <;> assumption
  case writeLoadingState => apply Executes.writeLoadingState <;> assumption
  case requestModule => apply Executes.requestModule <;> assumption
  case takeRequest => apply Executes.takeRequest <;> assumption
  case requestDynamic => apply Executes.requestDynamic <;> assumption
  case takeDynamicRequest => apply Executes.takeDynamicRequest <;> assumption
  case newScript => apply Executes.newScript <;> assumption
  case readScript => apply Executes.readScript <;> assumption
  case readImportHistory => apply Executes.readImportHistory <;> assumption
  case writeImportHistory => apply Executes.writeImportHistory <;> assumption
  case supportedAttributes => apply Executes.supportedAttributes <;> assumption
  case moduleEnv => apply Executes.moduleEnv <;> assumption
  case newGlobalEnv => apply Executes.newGlobalEnv <;> assumption
  case newEnv => apply Executes.newEnv <;> assumption
  case readEnv => apply Executes.readEnv <;> assumption
  case writeEnv => apply Executes.writeEnv <;> assumption
  case string => apply Executes.string <;> assumption
  case shortestDecimal => apply Executes.shortestDecimal <;> assumption
  case format => apply Executes.format <;> assumption
  case bigText => apply Executes.bigText <;> assumption

def Frames.restricted (frames : Frames δ) : Frames (withoutFunctionCode δ) where
  eval _ _ _ := none
  method stack o c m :=
    if enters : entersFunction c m then none
    else (frames.method stack o c m).map fun proved =>
      ⟨proved.body, by simp [withoutFunctionCode,enters,proved.defined], proved.frame⟩

def checkJob (δ : Dispatch) (frames : Frames δ) (fuel : Nat) (s : Supply)
    (h : Heap) (request : Program α) (realm : Option Realm) :
    Search (fun f out => Runs δ h request f out ∧
      (realm = none → Runs (withoutFunctionCode δ) h request f out)) := do
  match mode : realm with
  | some _ =>
    let ⟨f,out,next,proof⟩ ← evaluateWith δ frames fuel s h request
    return ⟨f,out,next,proof,by simp [mode]⟩
  | none =>
    let ⟨f,out,next,proof⟩ ← evaluateWith (withoutFunctionCode δ) frames.restricted fuel s h request
    return ⟨f,out,next,restoreDispatch proof,fun _ => proof⟩

end Ecma262.Runtime.Runner
