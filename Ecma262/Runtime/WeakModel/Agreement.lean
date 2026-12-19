module

public import Ecma262.Runtime.Recording
public import Ecma262.Runtime.WeakContinuity.Extended.Commands

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.WeakModel
open WeakProcessing WeakContinuity.Extended

set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

variable {δ : Dispatch} {xs ys : Targets} {h f : Heap} {es es' : List Event}
  {p : Program α} {out : Outcome α}

/-- A finite execution can only test the mask at the non-empty
WeakRef targets that it actually dereferences. Compare masks at those
identities only, including sites inside nested invocations. -/
def Agrees (xs ys : Targets) (es : List Event) :=
  ∀ v result, Event.read v result ∈ es → (v ∈ xs ↔ v ∈ ys)

theorem Agrees.left (same : Agrees xs ys (es ++ es')) : Agrees xs ys es :=
  fun v out mem => same v out (List.mem_append_left _ mem)

theorem Agrees.right (same : Agrees xs ys (es ++ es')) : Agrees xs ys es' :=
  fun v out mem => same v out (List.mem_append_right _ mem)

private theorem primitive {op : Command α} (direct : Recording.leaf op = true)
    (step : Executes (obliviousDispatch δ xs) h op f out)
    (same : Agrees xs ys (emit h op f out none)) :
    Executes (obliviousDispatch δ ys) h op f out := by
  cases step <;> try contradiction
  case derefTarget =>
    rename_i v
    have eq := same v _ (.head _)
    simp only [Dispatch.derefHeap,Dispatch.derefResult,obliviousDispatch,eq]
    exact .derefTarget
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

/-- Replay exactly the same execution, including intermediate effects,
allocation choices, callback continuations and suspension points. The
heap can contain arbitrary other WeakRefs, including to hidden values. -/
theorem transfer (run : Recording.Runs @emit (obliviousDispatch δ xs) h p f out es) :
    Agrees xs ys es → Recording.Runs @emit (obliviousDispatch δ ys) h p f out es := by
  induction run using Recording.Runs.rec
    (motive_2 := fun {_ _} a s body b ans log _ =>
      Agrees xs ys log → Recording.Repeats @emit (obliviousDispatch δ ys) a s body b ans log)
    (motive_3 := fun {_} a task b point resume log _ =>
      Agrees xs ys log → Recording.Suspends @emit (obliviousDispatch δ ys) a task b point resume log)
    (motive_4 := fun a ctx cap task b log _ =>
      Agrees xs ys log → Recording.AsyncRun @emit (obliviousDispatch δ ys) a ctx cap task b log)
    (motive_5 := fun {_} a op b ans log _ =>
      Agrees xs ys log → Recording.Executes @emit (obliviousDispatch δ ys) a op b ans log)
  case saveGenerator fresh _ tail => exact fun eq => .saveGenerator fresh (tail eq)
  case startAsync _ _ run tail => exact fun eq => .startAsync (run eq.left) (tail eq.right)
  case done => exact fun _ => .done
  case step _ _ cmd tail => exact fun eq => .step (cmd eq.left) (tail eq.right)
  case loop _ _ body tail => exact fun eq => .loop (body eq.left) (tail eq.right)
  case stop _ run eq => exact .stop (run eq)
  case abrupt _ run eq => exact .abrupt (run eq)
  case more _ _ run tail eq => exact .more (run eq.left) (tail eq.right)
  case here _ => exact .here
  case yielded _ => exact .yielded
  case saveGenerator fresh _ => exact fun tail eq => .saveGenerator fresh (tail eq)
  case step _ _ cmd => exact fun tail eq => .step (cmd eq.left) (tail eq.right)
  case nested _ _ run tail eq => exact .nested (run eq.left) (tail eq.right)
  case afterLoop _ _ run tail eq => exact .afterLoop (run eq.left) (tail eq.right)
  case inLoop _ run eq => exact .inLoop (run eq)
  case nextIteration _ _ run tail eq => exact .nextIteration (run eq.left) (tail eq.right)
  case finish _ _ run tail eq => exact .finish (run eq.left) (tail eq.right)
  case wait _ top fresh run eq => exact .wait (run eq) top fresh
  case leaf direct cmd eq => exact .leaf direct (primitive direct cmd eq)
  case waiter access step _ => exact .waiter access step
  case resumeNotified _ run eq => exact .resumeNotified (run eq)
  case resumeTimeout _ _ time run eq => exact .resumeTimeout (time eq.left) (run eq.right)
  case makeJobCallback _ run eq => exact .makeJobCallback (run eq)
  case enterJobCallback _ run eq => exact .enterJobCallback (run eq)
  case leaveJobCallback _ run eq => exact .leaveJobCallback (run eq)
  case generatorFinish found _ run eq => exact .generatorFinish found (run eq)
  case generatorPause found _ stack run eq => exact .generatorPause found (run eq) stack
  case resumeAsync found _ run eq => exact .resumeAsync found (run eq)
  case debugAction _ run eq => exact .debugAction (run eq)
  case ensureCompile _ valid run eq => exact .ensureCompile (run eq) valid
  case directEval defined _ run eq => exact .directEval defined (run eq)
  case resizeBuffer _ allowed run eq => exact .resizeBuffer (run eq) allowed
  case growBuffer _ allowed run eq => exact .growBuffer (run eq) allowed
  case hostEnsure _ consistent valid run eq => exact .hostEnsure (run eq) consistent valid
  case hostLoadImportedModule _ run eq => exact .hostLoadImportedModule (run eq)
  case getImportMetaProperties _ run eq => exact .getImportMetaProperties (run eq)
  case finalizeImportMeta _ run eq => exact .finalizeImportMeta (run eq)
  case syntheticSteps found _ run eq => exact .syntheticSteps found (run eq)
  case invoke cell method _ run eq => exact .invoke cell method (run eq)

/-- If the new mask cannot produce these endpoints, *every* execution
producing them used a target on which the two masks disagree. -/
theorem difference (run : Runs (obliviousDispatch δ xs) h p f out)
    (miss : ¬ Runs (obliviousDispatch δ ys) h p f out) :
    ∃ log, Recording.Runs @emit (obliviousDispatch δ xs) h p f out log ∧
      ∃ v ans, Event.read v ans ∈ log ∧ ¬(v ∈ xs ↔ v ∈ ys) := by
  obtain ⟨log,record⟩ := Recording.record @emit run
  refine ⟨log,record,?_⟩
  apply Classical.byContradiction
  intro no
  exact miss (transfer record (fun v ans mem => Classical.byContradiction fun ne =>
    no ⟨v,ans,mem,ne⟩)).erase

end Ecma262.Runtime.WeakModel
