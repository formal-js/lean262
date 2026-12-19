module

public import Ecma262.Runtime.Core

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ImportLedger.Erasure

set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

/-- Replace only the two reverse-chronological histories. The pending
queues retain every request and its position. -/
def replace (h : Heap) (gs : List LoadRequest) (ds : List DynamicLoadRequest) : Heap :=
  {h with issuedGraph := gs, issuedDynamic := ds}

/-- These are the three implementation choices that receive a whole
heap. Their decisions must be independent of the two histories. The
operational semantics alone does not restrict arbitrary host callbacks. -/
structure Independent (δ : Dispatch) : Prop where
  allocate : ∀ h gs ds n shared, δ.host.canAllocate (replace h gs ds) n shared =
    δ.host.canAllocate h n shared
  code : ∀ h gs ds o, δ.host.codeForEval (replace h gs ds) o = δ.host.codeForEval h o
  schedule : ∀ policy, δ.sortPolicy = some policy → ∀ obj items h gs ds history,
    policy.next obj items (replace h gs ds) history = policy.next obj items h history

/-- The same two new prefixes work for *all* replacement histories. The
rest of the final heap and the result encoded by R are identical. -/
def Replay (h f : Heap) (R : Heap → Heap → Prop) : Prop :=
  ∃ gs ds, f.issuedGraph = gs ++ h.issuedGraph ∧ f.issuedDynamic = ds ++ h.issuedDynamic ∧
    ∀ g d, R (replace h g d) (replace f (gs ++ g) (ds ++ d))

private theorem chain {h m f : Heap} {A B C : Heap → Heap → Prop}
    (a : Replay h m A) (b : Replay m f B)
    (join : ∀ x y z, A x y → B y z → C x z) : Replay h f C := by
  obtain ⟨gs,ds,g,d,one⟩ := a
  obtain ⟨gs',ds',g',d',two⟩ := b
  refine ⟨gs' ++ gs,ds' ++ ds,by rw [g',g,List.append_assoc],
    by rw [d',d,List.append_assoc],?_⟩
  intro u v
  rw [List.append_assoc,List.append_assoc]
  exact join _ _ _ (one u v) (two _ _)

variable {δ : Dispatch} {h f : Heap} {p : Program α} {out : Outcome α}

/-- Simultaneous transport of execution, iteration, suspension, async
frames and individual commands. No bound on the iteration count or the
size of either initial history is imposed. -/
theorem replay (ok : Independent δ) (run : Runs δ h p f out) :
    Replay h f (fun a b => Runs δ a p b out) := by
  induction run using Runs.rec
    (motive_2 := fun {_ _} h s body f out _ => Replay h f (fun a b => Repeats δ a s body b out))
    (motive_3 := fun {_} h p f point resume _ => Replay h f (fun a b => Suspends δ a p b point resume))
    (motive_4 := fun h ctx cap p f _ => Replay h f (fun a b => AsyncRun δ a ctx cap p b))
    (motive_5 := fun {_} h op f out _ => Replay h f (fun a b => Executes δ a op b out))
  case done => exact ⟨[],[],rfl,rfl,fun _ _ => .done⟩
  case here => exact ⟨[],[],rfl,rfl,fun _ _ => .here⟩
  case yielded => exact ⟨[],[],rfl,rfl,fun _ _ => .yielded⟩
  case startAsync _ _ first next => exact chain first next fun _ _ _ a b => .startAsync a b
  case step _ _ first next => exact chain first next fun _ _ _ a b => .step a b
  case loop _ _ first next => exact chain first next fun _ _ _ a b => .loop a b
  case more _ _ first next => exact chain first next fun _ _ _ a b => .more a b
  case step _ _ first => intro next; exact chain first next fun _ _ _ a b => .step a b
  case nested _ _ first next => exact chain first next fun _ _ _ a b => .nested a b
  case afterLoop _ _ first next => exact chain first next fun _ _ _ a b => .afterLoop a b
  case nextIteration _ _ first next => exact chain first next fun _ _ _ a b => .nextIteration a b
  case resumeTimeout _ _ first next => exact chain first next fun _ _ _ a b => .resumeTimeout a b
  case finish _ _ first next =>
    obtain ⟨gs,ds,g,d,one⟩ := first
    obtain ⟨gs',ds',g',d',two⟩ := next
    refine ⟨gs' ++ gs,ds' ++ ds,?_,?_,?_⟩
    · rw [g',List.append_assoc]
      exact congrArg (gs' ++ ·) g
    · rw [d',List.append_assoc]
      exact congrArg (ds' ++ ·) d
    · intro u v
      rw [List.append_assoc,List.append_assoc]
      exact .finish (one u v) (two _ _)
  case saveGenerator fresh _ ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .saveGenerator fresh (go u v)⟩
  case saveGenerator fresh _ =>
    rintro ⟨gs,ds,g,d,go⟩
    exact ⟨gs,ds,g,d,fun u v => .saveGenerator fresh (go u v)⟩
  case wait a _ b _ _ _ _ _ _ top fresh ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .wait
      (h := replace a u v) (h' := replace b (gs ++ u) (ds ++ v)) (go u v) top fresh⟩
  case generatorFinish b _ a _ _ found _ ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .generatorFinish
      (h := replace a u v) (h' := replace b (gs ++ u) (ds ++ v)) found (go u v)⟩
  case generatorPause b point _ _ a _ _ found _ stack ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    cases point <;> exact ⟨gs,ds,g,d,fun u v => .generatorPause
      (h := replace a u v) (h' := replace b (gs ++ u) (ds ++ v)) found (go u v) stack⟩
  case resizeBuffer _ allowed ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .resizeBuffer (go u v)
      ⟨allowed.allowed,allowed.unchanged,allowed.attached⟩⟩
  case growBuffer _ allowed ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    cases allowed with
    | fallback => exact ⟨gs,ds,g,d,fun u v => .growBuffer (go u v) .fallback⟩
    | rangeError => exact ⟨gs,ds,g,d,fun u v => .growBuffer (go u v) .rangeError⟩
    | observed slot data cap fits kind update =>
      exact ⟨gs,ds,g,d,fun u v => .growBuffer (go u v) (.observed slot data cap fits kind update)⟩
  case sortNext chosen =>
    refine ⟨[],[],rfl,rfl,fun u v => ?_⟩
    rw [← ok.schedule _ chosen _ _ _ u v]
    exact .sortNext chosen
  case canAllocate =>
    refine ⟨[],[],rfl,rfl,fun u v => ?_⟩
    rw [← ok.allocate _ u v]
    exact .canAllocate
  case codeForEval =>
    refine ⟨[],[],rfl,rfl,fun u v => ?_⟩
    rw [← ok.code _ u v]
    exact .codeForEval
  case requestModule req => exact ⟨[req],[],rfl,rfl,fun _ _ => .requestModule⟩
  case requestDynamic req => exact ⟨[],[req],rfl,rfl,fun _ _ => .requestDynamic⟩
  case stop _ ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .stop (go u v)⟩
  case abrupt _ ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .abrupt (go u v)⟩
  case inLoop _ ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .inLoop (go u v)⟩
  case resumeNotified _ ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .resumeNotified (go u v)⟩
  case makeJobCallback _ ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .makeJobCallback (go u v)⟩
  case enterJobCallback _ ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .enterJobCallback (go u v)⟩
  case leaveJobCallback _ ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .leaveJobCallback (go u v)⟩
  case resumeAsync found _ ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .resumeAsync found (go u v)⟩
  case debugAction _ ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .debugAction (go u v)⟩
  case ensureCompile _ valid ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .ensureCompile (go u v) valid⟩
  case directEval defined _ ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .directEval defined (go u v)⟩
  case hostEnsure _ consistent valid ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .hostEnsure (go u v) consistent valid⟩
  case hostLoadImportedModule _ ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .hostLoadImportedModule (go u v)⟩
  case getImportMetaProperties _ ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .getImportMetaProperties (go u v)⟩
  case finalizeImportMeta _ ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .finalizeImportMeta (go u v)⟩
  case syntheticSteps found _ ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .syntheticSteps found (go u v)⟩
  case invoke cell method _ ih =>
    obtain ⟨gs,ds,g,d,go⟩ := ih
    exact ⟨gs,ds,g,d,fun u v => .invoke cell method (go u v)⟩
  -- Remaining primitive commands leave both histories unchanged.
  all_goals refine ⟨[],[],rfl,rfl,fun _ _ => ?_⟩
  case startEnumeration => apply Executes.startEnumeration <;> assumption
  case enumerationChoice => apply Executes.enumerationChoice <;> assumption
  case newPrivateName => apply Executes.newPrivateName <;> assumption
  case generatorKind => apply Executes.generatorKind <;> assumption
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
  case waiter => apply Executes.waiter <;> assumption
  case enqueueWaitTimeout => apply Executes.enqueueWaitTimeout <;> assumption
  case pause => apply Executes.pause <;> assumption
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
  case takeRequest => apply Executes.takeRequest <;> assumption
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


private theorem move (ok : Independent δ)
    (run : Runs δ (replace h g d) p (replace f (gs ++ g) (ds ++ d)) out)
    (newG : List LoadRequest) (newD : List DynamicLoadRequest) :
    Runs δ (replace h newG newD) p (replace f (gs ++ newG) (ds ++ newD)) out := by
  obtain ⟨a,b,hg,hd,next⟩ := replay ok run
  obtain rfl : gs = a := List.append_cancel_right (show gs ++ g = a ++ g from hg)
  obtain rfl : ds = b := List.append_cancel_right (show ds ++ d = b ++ d from hd)
  exact next newG newD

/-- Finite runs with prescribed result, prescribed ordinary heap fields
and prescribed histories of new requests are invariant in both directions
under replacement of the initial histories. This covers abrupt results. -/
theorem replace_iff (ok : Independent δ) :
    Runs δ (replace h g d) p (replace f (gs ++ g) (ds ++ d)) out ↔
    Runs δ (replace h g' d') p (replace f (gs ++ g') (ds ++ d')) out :=
  ⟨fun run => move ok run _ _, fun run => move ok run _ _⟩

/-- A raw implementation can inspect the Heap parameter of canAllocate.
This deliberately history-dependent host demonstrates the need to check
the implementation choices before erasing the ledger. -/
def inspecting (δ : Dispatch) : Dispatch :=
  {δ with host := {δ.host with canAllocate := fun h _ _ => h.issuedGraph.isEmpty}}

private def observed (δ : Dispatch) (h : Heap) :
    {α : Type} → Command α → Outcome α → Prop
  | _, .canAllocate n shared, y => y = .ok (δ.host.canAllocate h n shared)
  | _, .codeForEval o, y => y = .ok (δ.host.codeForEval h o)
  | _, .sortNext obj items history, y =>
    ∀ policy, δ.sortPolicy = some policy → y = .ok (policy.next obj items h history)
  | _, _, _ => True

private theorem result {cmd : Command α} (run : Executes δ h cmd f out) :
    observed δ h cmd out := by
  cases run <;> try exact True.intro
  case canAllocate => rfl
  case codeForEval => rfl
  case sortNext chosen =>
    intro policy eq
    cases Option.some.inj (chosen.symm.trans eq)
    rfl

/-- Each implementation choice can be queried directly. Thus even
preserving only the outcome, without any condition on the final heap,
requires all three independence conditions. -/
theorem independent_iff (δ : Dispatch) :
    Independent δ ↔ ∀ {α : Type} {h f} {p : Program α} {out},
      Runs δ h p f out → ∀ gs ds, ∃ f', Runs δ (replace h gs ds) p f' out := by
  constructor
  · intro ok α h f p out run gs ds
    obtain ⟨_,_,_,_,again⟩ := replay ok run
    exact ⟨_,again gs ds⟩
  intro transport
  have probe {α : Type} {cmd : Command α} {out : Outcome α} {h : Heap}
      (effect : Executes δ h cmd h out) (gs : List LoadRequest) (ds : List DynamicLoadRequest) :
      observed δ (replace h gs ds) cmd out := by
    have run : Runs δ h (Program.issue cmd) h out := .step effect .done
    obtain ⟨_,again⟩ := transport run gs ds
    cases again with
    | step cmd tail => cases tail; exact result cmd
  constructor
  · intro h gs ds n shared
    have eq := probe (.canAllocate (h := h) (size := n) (shared := shared)) gs ds
    exact (Except.ok.inj eq).symm
  · intro h gs ds o
    have eq := probe (.codeForEval (h := h) (o := o)) gs ds
    exact (Except.ok.inj eq).symm
  · intro policy chosen obj items h gs ds history
    have eq := probe (.sortNext (h := h) (obj := obj) (items := items)
      (history := history) chosen) gs ds
    exact (Except.ok.inj (eq policy chosen)).symm

theorem counterexample (δ : Dispatch) (h : Heap) (req : LoadRequest) :
    let p := Program.issue (.canAllocate 1 false)
    Runs (inspecting δ) (replace h [] []) p (replace h [] []) (.ok true) ∧
    Runs (inspecting δ) (replace h [req] []) p (replace h [req] []) (.ok false) ∧
    ∀ f, ¬ Runs (inspecting δ) (replace h [req] []) p f (.ok true) := by
  refine ⟨.step .canAllocate .done,.step .canAllocate .done,?_⟩
  intro f run
  cases run with
  | step cmd next =>
    cases next
    have bad : (Except.ok true : Outcome Bool) = .ok false := result cmd
    cases bad

end Ecma262.Runtime.ImportLedger.Erasure
