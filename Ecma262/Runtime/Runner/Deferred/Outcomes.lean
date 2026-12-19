module

public import Ecma262.Runtime.Runner.Deferred.Accounting
public import Ecma262.Runtime.Runner.Series.ModuleNegative

@[expose] public section

namespace Ecma262.Runtime.Runner.Deferred
open ImportLedger
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- An observed prefix may still have outstanding requests. Keep them
in the accounting until the runner checks for quiescence. -/
def Reconciled (δ : Dispatch) (r : Realm) (files : Directory) (f : Heap) :=
  ∃ gs ds events, Answers δ r gs ds events ∧ Accounts gs ds f ∧ Balanced f events.length ∧
    Consistent δ r files events ∧ Repeatable events

theorem Reconciled.finish (receipt : Reconciled δ r files f)
    (quiet : Series.synchronous {f with rejectionEvents := []} = true) :
    ∃ events, Complete δ r files f events := by
  obtain ⟨_,_,_,answers,prior,bal,good,same⟩ := receipt
  exact ⟨_,close answers prior bal good same quiet⟩

theorem Reconciled.observe (receipt : Reconciled δ r files f)
    (run : Runs δ f program h out) (checked : Balanced h (taken f)) :
    Reconciled δ r files h := by
  obtain ⟨_,_,_,answers,prior,bal,good,same⟩ := receipt
  rw [bal.count] at checked
  exact ⟨_,_,_,answers,runtime run _ _ prior,checked,good,same⟩

theorem Audited.prefix
    (jobs : Audited (dispatch caller localHost) r files cache h f last 0 observed)
    (sourced : Sourced (dispatch caller localHost) r files cache)
    (initial : Accounts [] [] h) (read : Between f observed) :
    Reconciled (dispatch caller localHost) r files observed := by
  obtain ⟨_,steps,bal⟩ := jobs
  obtain ⟨_,path,count⟩ := steps.serviced sourced (preservesInputs caller {} localHost (some StableSort.policy) r)
  obtain ⟨_,_,answers,prior⟩ := path.accounts initial
  obtain ⟨kept,origin,_⟩ := path.log.retained
  have good := kept.consistent origin
  rw [Nat.zero_add,← count] at bal
  exact ⟨_,_,_,answers,read _ _ prior,bal,good,good.repeatable path.failures⟩

theorem Audited.both
    (first : Audited (dispatch caller localHost) r files cache h f shared 0 f)
    (last : Audited (dispatch caller localHost) r files shared h' f' final (taken f) observed)
    (sourced : Sourced (dispatch caller localHost) r files cache)
    (initial : Accounts [] [] h) (middle : Between f h') (read : Between f' observed) :
    Reconciled (dispatch caller localHost) r files observed := by
  have parsing : PreservesInputs (dispatch caller localHost) r := preservesInputs caller {} localHost (some StableSort.policy) r
  obtain ⟨_,a,p⟩ := first
  obtain ⟨_,b,q⟩ := last
  obtain ⟨left,one,n⟩ := a.serviced sourced parsing
  obtain ⟨held,common,_⟩ := one.log.retained
  obtain ⟨right,two,m⟩ := b.serviced common parsing
  obtain ⟨kept,origin,retain⟩ := two.log.retained
  have retainBoth : Retained (left ++ right) final := by
    intro t addr mid hit
    rcases List.mem_append.mp hit with prev | after
    · exact retain _ _ (held _ _ _ prev)
    · exact kept _ _ _ after
  have good := retainBoth.consistent origin
  obtain ⟨_,_,answers,part⟩ := one.accounts initial
  obtain ⟨_,_,more,all⟩ := two.accounts (middle _ _ part)
  rw [p.count,Nat.zero_add,← n,← m,← List.length_append] at q
  exact ⟨_,_,_,answers.append more,read _ _ all,q,good,
    good.repeatable (one.failures.append two.failures)⟩

end Ecma262.Runtime.Runner.Deferred

namespace Ecma262.Runtime.Runner.Series
open Deferred ImportLedger
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ScriptJobs.imports
    (ok : ScriptJobs.classify (ScriptJobs.run p libs setup src files fuel jobLimit timerLimit) = .normal) :
    let r := RealmLayout.realm p
    let δ := dispatch r (Deferred.host p.agentSignifier p.agentCanSuspend)
    ∃ final value events, ScriptJobs.Trace δ r libs src files final (.ok (.ok (.normal value))) ∧
      Complete δ r files final events ∧ Rejections.settled final = true ∧
      Nonempty (Memory.ExecutionWitness (Waiters.execution p.agentSignifier final)) := by
  obtain ⟨_,_,quiet,trace,verified⟩ := ScriptJobs.classified ok
  have proof := trace
  cases trace with
  | finished start ran idle jobs =>
    have initial := runtime idle _ _ (runtime ran _ _ (runtime start _ _ atStart))
    have receipt := jobs.prefix (by intro _ _ hit; contradiction) initial (fun _ _ => id)
    obtain ⟨_,done⟩ := receipt.finish (Rejections.settled_iff.mp quiet).1
    exact ⟨_,_,_,proof,done,quiet,⟨verified.witness⟩⟩

theorem Async.imports
    (ok : Async.classify (Async.run p libs setup src files fuel jobLimit timerLimit) = .completed) :
    let r := RealmLayout.realm p
    let δ := dispatch r (Deferred.host p.agentSignifier p.agentCanSuspend)
    ∃ final events, Async.Trace δ r libs src files final (.ok (.output (.string Async.marker) .undefined)) ∧
      Complete δ r files final events ∧ Rejections.settled final = true ∧
      Nonempty (Memory.ExecutionWitness (Waiters.execution p.agentSignifier final)) := by
  obtain ⟨_,quiet,trace,verified⟩ := Async.classified ok
  have proof := trace
  cases trace with
  | finished start ran idle jobs read =>
    have initial := runtime idle _ _ (runtime ran _ _ (runtime start _ _ atStart))
    have receipt := jobs.prefix (by intro _ _ hit; contradiction) initial (runtime read)
    obtain ⟨_,done⟩ := receipt.finish (Rejections.settled_iff.mp quiet).1
    exact ⟨_,_,proof,done,quiet,⟨verified.witness⟩⟩

theorem ModuleEntry.Start.accounts (start : ModuleEntry.Start δ r libs log ready) :
    Accounts [] [] ready := by
  cases log <;> exact runtime start _ _ atStart

theorem ModuleEntry.Trace.reconciled
    (trace : ModuleEntry.Trace (dispatch caller localHost) r libs log name src files final
      (.ok result)) (valid : result ≠ .syntaxError ∧ result ≠ .pending) :
    Reconciled (dispatch caller localHost) r (directory name src files) final := by
  cases trace with
  | syntaxError => exact False.elim (valid.1 rfl)
  | pending => exact False.elim (valid.2 rfl)
  | resolutionError path failed balance =>
    cases path with
    | intro start parsed requested jobs =>
      have initial := runtime requested _ _ (runtime parsed _ _ start.accounts)
      exact (jobs.prefix (root_sourced parsed) initial (fun _ _ => id)).observe failed balance
  | evaluated path linked ran jobs read =>
    cases path with
    | intro start parsed requested loads =>
      have initial := runtime requested _ _ (runtime parsed _ _ start.accounts)
      exact loads.both jobs (root_sourced parsed) initial
        ((runtime linked).trans (runtime ran)) (runtime read)

theorem ModuleEntry.imports
    (ok : ModuleEntry.classify (ModuleEntry.run p libs setup name src files fuel jobLimit timerLimit) =
      .ok .fulfilled) :
    let r := RealmLayout.realm p
    let δ := dispatch r (Deferred.host p.agentSignifier p.agentCanSuspend)
    ∃ final events, EvaluatedGraph δ r libs none name src files final ∧
      Complete δ r (directory name src files) final events ∧ Rejections.settled final = true ∧
      Nonempty (Memory.ExecutionWitness (Waiters.execution p.agentSignifier final)) := by
  obtain ⟨_,quiet,trace,verified⟩ := ModuleEntry.classified ok
  obtain ⟨_,done⟩ := (trace.reconciled ⟨(by intro e; cases e),(by intro e; cases e)⟩).finish
    (Rejections.settled_iff.mp quiet).1
  exact ⟨_,_,trace.evaluatedGraph,done,quiet,⟨verified.witness⟩⟩

theorem AsyncModule.imports
    (ok : Async.classify (AsyncModule.run p libs setup name src files fuel jobLimit timerLimit) =
      .completed) :
    let r := RealmLayout.realm p
    let δ := dispatch r (Deferred.host p.agentSignifier p.agentCanSuspend)
    ∃ log h final events, ModuleEntry.EvaluatedGraph δ r libs (some log) name src files h ∧
      Runs δ h (Async.observe r log) final (.ok (.string Async.marker,.undefined)) ∧
      Complete δ r (ModuleEntry.directory name src files) final events ∧ Rejections.settled final = true ∧
      Nonempty (Memory.ExecutionWitness (Waiters.execution p.agentSignifier final)) := by
  obtain ⟨_,quiet,trace,verified⟩ := Async.classified ok
  cases trace with
  | output path read balance =>
    have receipt := (path.reconciled ⟨(by intro e; cases e),(by intro e; cases e)⟩).observe read balance
    obtain ⟨_,done⟩ := receipt.finish (Rejections.settled_iff.mp quiet).1
    exact ⟨_,_,_,_,path.evaluatedGraph,read,done,quiet,⟨verified.witness⟩⟩

theorem ModuleNegative.imports
    (ok : ModuleNegative.classify
      (ModuleNegative.run p libs setup name src files phase expected fuel jobLimit timerLimit) = .matched) :
    let r := RealmLayout.realm p
    let δ := dispatch r (Deferred.host p.agentSignifier p.agentCanSuspend)
    ∃ final promise events,
      ModuleNegative.Trace δ r libs name src files phase expected final (.ok (some promise)) ∧
      Complete δ r (ModuleEntry.directory name src files) final events ∧
      ModuleNegative.quiet final promise = true ∧
      Nonempty (Memory.ExecutionWitness (Waiters.execution p.agentSignifier final)) := by
  obtain ⟨_,_,quiet,trace,verified⟩ := ModuleNegative.classified ok
  have original := trace
  generalize eq : (Except.ok (some _) : Outcome (Option ObjectId)) = ans at trace
  cases trace with
  | wrong => cases eq
  | examined path found inspection balance =>
    have result := ModuleNegative.failure_iff.mp found
    have valid := path.reconciled (by rcases result with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact ⟨(by intro e; cases e),(by intro e; cases e)⟩)
    obtain ⟨_,done⟩ := (valid.observe inspection balance).finish (ModuleNegative.quiet_iff.mp quiet).1
    exact ⟨_,_,_,original,done,quiet,⟨verified.witness⟩⟩

end Ecma262.Runtime.Runner.Series
