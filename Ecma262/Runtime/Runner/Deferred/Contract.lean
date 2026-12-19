module

public import Ecma262.Runtime.Runner.Deferred.Delivery
public import Ecma262.Runtime.JSONModuleQueue
public import Ecma262.Runtime.Runner.Series.AsyncModule
public import Ecma262.Runtime.Runner.Series.ScriptJobs

@[expose] public section

namespace Ecma262.Runtime.Runner.Deferred
open Grammar
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

theorem preservesInputs (r : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) (home : Realm) :
    PreservesInputs (ecmaDispatch r opts host policy) home := by
  apply inputs
  intro text h f result run
  obtain ⟨graph,dynamic⟩ := JSONModuleQueue.preserved run
  exact ⟨graph,dynamic,ImportLedger.runtime run⟩

/-- The request comparison and JSON rules apply to all pairs of
successful responses, including those from different queue kinds. -/
structure Consistent (δ : Dispatch) (r : Realm) (files : Directory) (events : List Response) : Prop where
  same : ∀ t u a b m n, Response.mk t a (.ok m) ∈ events →
    Response.mk u b (.ok n) ∈ events →
    moduleRequestsEqual (query a) (query b) = true → m = n
  json : ∀ t a m, Response.mk t a (.ok m) ∈ events →
    ModuleLoading.jsonRequest (query a) = true →
    ∃ text h f, files.json.lookup a.1 = some text ∧ Runs δ h (parseJSONModule r text) f (.ok m)
  origin : ∀ t a m, Response.mk t a (.ok m) ∈ events → Origin δ r files a m

theorem Retained.consistent (kept : Retained events cache) (sourced : Sourced δ r files cache) :
    Consistent δ r files events :=
  ⟨fun _ _ _ _ _ _ => kept.unique,fun _ _ _ => kept.json sourced,
    fun _ _ _ hit => sourced _ _ (kept _ _ _ hit)⟩

theorem complete (path : History (dispatch r localHost) home files cache h f last) :
    ∃ events, Serviced (dispatch r localHost) home files cache h f last events ∧
      Consistent (dispatch r localHost) home files events := by
  obtain ⟨_,events⟩ := (serviced_iff (preservesInputs r {} localHost (some StableSort.policy) home)).mp path
  have ⟨kept,sourced,_⟩ := events.log.retained
  exact ⟨_,events,kept.consistent sourced⟩

theorem together (load : History (dispatch r localHost) home files cache h f shared)
    (eval : History (dispatch r localHost) home files shared h' f' last) :
    ∃ left right, Serviced (dispatch r localHost) home files cache h f shared left ∧
      Serviced (dispatch r localHost) home files shared h' f' last right ∧
      Consistent (dispatch r localHost) home files (left ++ right) := by
  obtain ⟨_,one,_⟩ := complete load
  obtain ⟨_,two,_⟩ := complete eval
  obtain ⟨kept,sourced,extendsCache⟩ := two.log.retained
  refine ⟨_,_,one,two,Retained.consistent ?_ sourced⟩
  intro t a m hit
  rcases List.mem_append.mp hit with early | late
  · exact extendsCache _ _ (one.log.retained.1 _ _ _ early)
  · exact kept _ _ _ late

end Ecma262.Runtime.Runner.Deferred

namespace Ecma262.Runtime.Runner.Series
open Deferred

theorem ModuleEntry.EvaluatedGraph.deliveries
    (graph : ModuleEntry.EvaluatedGraph (dispatch r localHost) home libs log name src files final) :
    let offered := ModuleEntry.directory name src files
    let δ := dispatch r localHost
    ∃ m loading loaded shared running settled last left right promise evalPromise value opened,
      Serviced δ home offered [((name,false),m)] loading loaded shared left ∧
      Runs δ loaded (ModuleEntry.link home m promise) opened (.ok true) ∧
      Runs δ opened (ModuleEntry.launch home m) running (.ok evalPromise) ∧
      Serviced δ home offered shared running settled last right ∧
      Consistent δ home offered (left ++ right) ∧
      Runs δ settled (ModuleEntry.poll evalPromise) final (.ok (some value)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,load,link,launch,eval,_,_,_,poll⟩ := graph
  obtain ⟨_,_,left,right,ok⟩ := together load eval
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,left,link,launch,right,ok,poll⟩

end Ecma262.Runtime.Runner.Series
