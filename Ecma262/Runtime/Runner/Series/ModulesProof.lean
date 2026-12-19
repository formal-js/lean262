module

public import Ecma262.Runtime.Runner.Series.Modules

@[expose] public section

namespace Ecma262.Runtime.Runner.Series.ModuleEntry
open Deferred
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem root_sourced
    (parsed : Runs δ ready (parseSourceModule r src) stored (.ok (.ok m))) :
    Sourced δ r (directory name src files) [((name,false),m)] := by
  intro key id known
  simp only [List.lookup] at known
  cases eq : key == (name,false) with
  | false => rw [eq] at known; contradiction
  | true =>
    rw [eq] at known
    cases known
    have same := eq_of_beq eq
    subst key
    obtain ⟨tree,code,accepted,compiled,fresh,record⟩ :=
      SourceSuccess.module_code (SourceSuccess.reported parsed)
    exact .js (by simp [Directory.input,directory]) parsed accepted compiled fresh record

theorem Loaded.sourced (path : Loaded δ r libs log name src files m promise h cache) :
    Sourced δ r (directory name src files) cache ∧ cache.lookup (name,false) = some m := by
  cases path with
  | intro _ parsed _ jobs =>
    exact ⟨jobs.schedule.sourced (root_sourced parsed),jobs.schedule.preserves (by simp [List.lookup])⟩

theorem classified {rel : Heap → Outcome Result → Prop} {s : Search rel}
    (ok : classify s = .ok .fulfilled) :
    ∃ h, Rejections.settled h = true ∧ rel h (.ok .fulfilled) := by
  cases s with
  | error => contradiction
  | ok a =>
    obtain ⟨h,out,_,proof⟩ := a
    cases out with
    | error => contradiction
    | ok result =>
      cases result <;> simp [classify] at ok
      exact ⟨_,ok,proof⟩

def Harness (δ : Dispatch) (r : Realm) (libs : List SourceText) (log : Option ObjectId)
    (initial ready : Heap) : Prop :=
  match log with
  | none => EvaluatedList δ r initial libs ready
  | some out => ∃ mid, Evaluated δ r initial Async.install mid (.normal (some (.object out))) ∧
      EvaluatedList δ r mid libs ready

theorem Start.harness (path : Start δ r libs log ready) :
    ∃ initial, Runs δ empty (initializeHostDefinedRealm r) initial (.ok ()) ∧
      Harness δ r libs log initial ready := by
  cases log with
  | none =>
    obtain ⟨_,_,init,harness⟩ := Series.split path
    exact ⟨_,init,list_iff.mp (load_iff.mp harness)⟩
  | some out =>
    obtain ⟨_,_,init,install,libs⟩ := Async.installed path
    exact ⟨_,init,_,install,libs⟩

def EvaluatedGraph (δ : Dispatch) (r : Realm) (libs : List SourceText) (log : Option ObjectId)
    (name : JSString) (src : SourceText) (files : Directory) (final : Heap) : Prop :=
  let offered := directory name src files
  ∃ initial ready stored m loading loaded linked cache openGraph running promise settled resultCache value,
    Runs δ empty (initializeHostDefinedRealm r) initial (.ok ()) ∧
    Harness δ r libs log initial ready ∧
    Runs δ ready (parseSourceModule r src) stored (.ok (.ok m)) ∧
    Runs δ stored (graph r m) loading (.ok loaded) ∧
    Deferred.History δ r offered [((name,false),m)] loading linked cache ∧
    Runs δ linked (link r m loaded) openGraph (.ok true) ∧
    Runs δ openGraph (launch r m) running (.ok promise) ∧
    Deferred.History δ r offered cache running settled resultCache ∧
    (∀ key id, cache.lookup key = some id → resultCache.lookup key = some id) ∧
    resultCache.lookup (name,false) = some m ∧ Sourced δ r offered resultCache ∧
    Runs δ settled (poll promise) final (.ok (some value))

theorem Trace.evaluatedGraph (trace : Trace δ r libs log name src files final (.ok .fulfilled)) :
    EvaluatedGraph δ r libs log name src files final := by
  generalize eq : (Except.ok Result.fulfilled : Outcome Result) = res at trace
  cases trace with
  | evaluated path linked ran jobs read =>
    rename_i answer
    cases answer with
    | error => cases eq
    | ok result =>
      cases result with
      | none => cases eq
      | some value =>
        have ⟨sourced,root⟩ := path.sourced
        cases path with
        | intro start parsed requested imports =>
          obtain ⟨_,init,harness⟩ := start.harness
          unfold EvaluatedGraph
          exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,init,harness,parsed,requested,
            (history_iff (root_sourced parsed)).mp imports.schedule,linked,ran,(history_iff sourced).mp jobs.schedule,
            fun _ _ => jobs.schedule.preserves,jobs.schedule.preserves root,jobs.schedule.sourced sourced,read⟩
  | _ => cases eq

theorem completed (ok : classify (run p libs setup name src files fuel jobLimit timerLimit) =
    .ok .fulfilled) :
    let r := RealmLayout.realm p
    let δ := dispatch r (Deferred.host p.agentSignifier p.agentCanSuspend)
    ∃ final, EvaluatedGraph δ r libs none name src files final ∧
      Rejections.settled final = true ∧
      Nonempty (Memory.ExecutionWitness (Waiters.execution p.agentSignifier final)) := by
  obtain ⟨final,quiet,trace,verified⟩ := classified ok
  exact ⟨_,trace.evaluatedGraph,quiet,⟨verified.witness⟩⟩

end Ecma262.Runtime.Runner.Series.ModuleEntry
