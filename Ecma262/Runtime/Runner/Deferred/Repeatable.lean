module

public import Ecma262.Runtime.Runner.Deferred.Contract
public import Ecma262.Runtime.SourceAgreement.Theorem

@[expose] public section

namespace Ecma262.Runtime.Runner.Deferred
open Grammar
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem impossibleJS
    (reject : Runs δ h (parseSourceModule r source) f (.ok (.error diagnostic)))
    (success : Runs δ h' (parseSourceModule r source) f' (.ok (.ok m))) : False := by
  obtain ⟨tree,code,ok,compiled,_⟩ := SourceSuccess.source_module success
  rcases (SourceModuleQueue.failure_iff.mp reject).2 with bad | ⟨other,accepted,err⟩
  · exact SourceRejection.no_accepted (SourceAgreement.agreement .module (sourceFeatures r {}) source.pointsOf) bad ⟨_,ok⟩
  · have eq := SourceAgreement.unique_source ok.parsed accepted.parsed
    subst other
    unfold SourceRejection.ModuleError at err
    rw [compiled] at err
    contradiction

theorem impossibleJSON
    (reject : Runs (dispatch caller localHost) h
      (reportSyntaxErrors r (parseJSONModule r source)) f (.ok (.error diagnostic)))
    (success : Runs δ h' (parseJSONModule r source) f' (.ok m)) : False := by
  obtain ⟨_,_,_,_,derived,_⟩ := JSONModuleAudit.normal_iff.mp success
  exact ((JSONModuleQueue.rejected_iff
    (JSONModuleQueue.standard caller {} localHost (some StableSort.policy))).mp reject).1 derived.text

/-- A failed parse or missing file in this immutable directory excludes
every successful origin, even from an earlier or later starting heap. -/
theorem failed_origin (step : Resolution (dispatch caller localHost) r req cache h f updated)
    (selected : Located files req) (failed : updated.lookup req.name = none)
    (origin : Origin (dispatch caller localHost) r files req.name m) : False := by
  cases step with
  | hit known => rw [known] at failed; contradiction
  | newModule => simp [List.lookup] at failed
  | missing _ absent =>
    have none := selected.1.trans absent
    cases origin <;> grind
  | failed _ offered read =>
    have source := selected.1.trans offered
    cases origin with
    | js located parsed =>
      cases Option.some.inj (source.symm.trans located)
      exact impossibleJS read parsed
    | json located parsed =>
      cases Option.some.inj (source.symm.trans located)
      exact impossibleJSON read parsed

def Failures (δ : Dispatch) (r : Realm) (files : Directory) (events : List Response) :=
  ∀ target a err m, Response.mk target a (.error err) ∈ events → ¬ Origin δ r files a m

theorem Serviced.failures
    (path : Serviced (dispatch caller localHost) r files cache h f last events) :
    Failures (dispatch caller localHost) r files events := by
  induction path with
  | done => simp [Failures]
  | next _ _ queued loaded _ saved _ ih =>
    intro t a err m mem origin
    rcases List.mem_cons.mp mem with eq | later
    · cases eq
      exact failed_origin loaded (picked queued) saved origin
    · exact ih _ _ _ _ later origin

/-- The first response need not come before the second in time. A
normal completion forces every other equivalent request to return
that same Module Record, ruling out both kinds of mixed history. -/
def Repeatable (events : List Response) :=
  ∀ t u a b m result, Response.mk t a (.ok m) ∈ events →
    Response.mk u b result ∈ events → moduleRequestsEqual (query a) (query b) = true →
      result = .ok m

theorem Consistent.repeatable (good : Consistent δ r files events)
    (failures : Failures δ r files events) : Repeatable events := by
  intro t u a b m result first second same
  cases (equal_iff a b).mp same
  cases result with
  | ok n => exact congrArg Except.ok (good.same _ _ _ _ _ _ first second same).symm
  | error err => exact False.elim (failures _ _ _ _ second (good.origin _ _ _ first))

theorem Failures.append (left : Failures δ r files xs) (right : Failures δ r files ys) :
    Failures δ r files (xs ++ ys) := by
  intro t a err m mem
  rcases List.mem_append.mp mem with early | late
  · exact left _ _ _ _ early
  · exact right _ _ _ _ late

end Ecma262.Runtime.Runner.Deferred

namespace Ecma262.Runtime.Runner.Series
open Deferred

theorem ModuleEntry.EvaluatedGraph.consistent_requests
    (graph : ModuleEntry.EvaluatedGraph (dispatch r localHost) home libs log name src files final) :
    let offered := directory name src files
    let δ := dispatch r localHost
    ∃ m loading loaded shared running settled last left right promise evalPromise value opened,
      Serviced δ home offered [((name,false),m)] loading loaded shared left ∧
      Runs δ loaded (link home m promise) opened (.ok true) ∧
      Runs δ opened (launch home m) running (.ok evalPromise) ∧
      Serviced δ home offered shared running settled last right ∧
      Consistent δ home offered (left ++ right) ∧ Repeatable (left ++ right) ∧
      Runs δ settled (poll evalPromise) final (.ok (some value)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,one,linked,ran,two,good,read⟩ := graph.deliveries
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,one,linked,ran,two,good,
    good.repeatable (one.failures.append two.failures),read⟩

theorem ScriptJobs.consistent_requests
    (ok : ScriptJobs.classify (ScriptJobs.run p libs setup src files fuel jobLimit timerLimit) = .normal) :
    let r := RealmLayout.realm p
    let δ := dispatch r (Deferred.host p.agentSignifier p.agentCanSuspend)
    ∃ initial ready value after cleared final cache events,
      Runs δ empty (initializeHostDefinedRealm r) initial (.ok ()) ∧
      EvaluatedList δ r initial libs ready ∧ Evaluated δ r ready src after (.normal value) ∧
      Runs δ after (Program.issue (.replaceContexts [])) cleared (.ok ()) ∧
      Serviced δ r files [] cleared final cache events ∧
      Consistent δ r files events ∧ Repeatable events ∧
      Rejections.settled final = true ∧
      Nonempty (Memory.ExecutionWitness (Waiters.execution p.agentSignifier final)) := by
  obtain ⟨_,_,_,_,_,_,_,_,init,harness,test,idle,log,_,_,_,balance,quiet,memory⟩ :=
    ScriptJobs.completed ok
  obtain ⟨_,delivered,good⟩ := Deferred.complete (recorded.mpr ⟨_,log⟩)
  exact ⟨_,_,_,_,_,_,_,_,init,harness,test,idle,delivered,good,
    good.repeatable delivered.failures,Rejections.settled_iff.mpr ⟨quiet,balance⟩,memory⟩

end Ecma262.Runtime.Runner.Series
