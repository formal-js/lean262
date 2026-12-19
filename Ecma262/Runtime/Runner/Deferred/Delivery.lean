module

public import Ecma262.Runtime.Runner.Deferred.Identity
public import Ecma262.Runtime.SourceModuleQueue
public import Ecma262.Runtime.ImportLedger

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Runner.Deferred
open Grammar
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Queue equality includes the actual graph state and the Promise
capability, which do not occur in the address used for resolution. -/
structure Queues (h before : Heap) : Prop where
  graph : before.loadRequests = h.loadRequests
  dynamic : before.dynamicRequests = h.dynamicRequests
  accounts : ImportLedger.Between h before

def graphResume (r : Realm) (g : LoadRequest) (res : ModuleCompletion) : Program Unit := do
  let work ← ModuleLoading.finish g res []
  ModuleLoading.run r graphModuleLoader g.state work

inductive Delivery (δ : Dispatch) (r : Realm) (h : Heap) (req : Request)
    (after : Heap) (res : ModuleCompletion) : Prop where
  | graph (kind : req.target = .graph) (front : h.loadRequests = g :: rest)
      (matching : g.request = query req.name) (kept : Queues h before)
      (popped : Runs δ before (Program.issue (.takeRequest 0))
        {before with loadRequests := rest} (.ok g))
      (resumed : Runs δ {before with loadRequests := rest} (graphResume r g res) after (.ok ())) :
      Delivery δ r h req after res
  | dynamic (kind : req.target = .dynamic) (empty : h.loadRequests = [])
      (front : h.dynamicRequests = d :: rest)
      (matching : d.request = query req.name) (kept : Queues h before)
      (popped : Runs δ before (Program.issue (.takeDynamicRequest 0))
        {before with dynamicRequests := rest} (.ok d))
      (resumed : Runs δ {before with dynamicRequests := rest} (DynamicImport.finish r d res) after (.ok ())) :
      Delivery δ r h req after res

private def observation (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .takeRequest i, out => ∃ g, h.loadRequests[i]? = some g ∧
      f = {h with loadRequests := h.loadRequests.eraseIdx i} ∧ out = .ok g
  | _, .takeDynamicRequest i, out => ∃ d, h.dynamicRequests[i]? = some d ∧
      f = {h with dynamicRequests := h.dynamicRequests.eraseIdx i} ∧ out = .ok d
  | _, .newObject _, _ => Queues h f
  | _, _, _ => True

private theorem observed {cmd : Command α} (step : Executes δ h cmd f out) :
    observation h f cmd out := by
  cases step <;> first | exact True.intro | exact ⟨rfl,rfl,fun _ _ => id⟩ | exact ⟨_,by assumption,rfl,rfl⟩

theorem delivered (front : Head h req) (kept : Queues h before)
    (resume : Runs δ before (finish r req.target res) after (.ok ())) :
    Delivery δ r h req after res := by
  unfold Head at front
  cases kind : req.target <;> rw [kind] at resume front
  · obtain ⟨g,rest,eq,matching⟩ := front
    obtain ⟨_,_,popped,continued⟩ := Series.split resume
    cases popped with
    | step step tail =>
      obtain ⟨_,first,same,out⟩ := observed step
      rw [kept.graph,eq] at first same
      cases first
      cases out
      cases same
      cases tail
      exact .graph kind eq matching kept (.step step .done) continued
  · obtain ⟨empty,d,rest,eq,matching⟩ := front
    obtain ⟨_,_,popped,continued⟩ := Series.split resume
    cases popped with
    | step step tail =>
      obtain ⟨_,first,same,out⟩ := observed step
      rw [kept.dynamic,eq] at first same
      cases first
      cases out
      cases same
      cases tail
      exact .dynamic kind empty eq matching kept (.step step .done) continued

theorem missing_queues (raised : Runs δ h (thrownValue r (.fault .typeError)) mid (.ok reason)) :
    Queues h mid := by
  obtain ⟨_,_,created,rest⟩ := Series.split raised
  cases rest
  cases created with
  | step step tail =>
    cases tail
    exact observed step

def PreservesInputs (δ : Dispatch) (r : Realm) :=
  ∀ {source h f result}, Runs δ h (Input.parse r source) f (.ok result) → Queues h f

theorem inputs (json : ∀ {text h f result},
    Runs δ h (reportSyntaxErrors r (parseJSONModule r text)) f (.ok result) → Queues h f) :
    PreservesInputs δ r := by
  intro source h f result run
  cases source with
  | js =>
    obtain ⟨g,d⟩ := SourceModuleQueue.js run
    exact ⟨g,d,ImportLedger.runtime run⟩
  | json => exact json run

theorem Resolution.delivery (step : Resolution δ r req cache h f updated)
    (front : Head h req) (parsing : PreservesInputs δ r) :
    ∃ res, Delivery δ r h req f res ∧ Cached updated req.name res := by
  cases step with
  | hit known resumed =>
    exact ⟨_,delivered front ⟨rfl,rfl,fun _ _ => id⟩ resumed,known⟩
  | newModule _ _ read resumed =>
    exact ⟨_,delivered front (parsing read) resumed,by simp [Cached,List.lookup,Except.toOption]⟩
  | failed absent _ read resumed => exact ⟨_,delivered front (parsing read) resumed,absent⟩
  | missing absent _ raised resumed =>
    exact ⟨_,delivered front (missing_queues raised) resumed,absent⟩

theorem Delivery.resumed (delivery : Delivery δ r h req f res) :
    ∃ before, Runs δ before (finish r req.target res) f (.ok ()) := by
  cases delivery with
  | graph kind _ _ _ popped continued | dynamic kind _ _ _ _ popped continued =>
    rw [kind]
    exact ⟨_,popped.bind_normal continued⟩

/-- Every entry in the list uses the payload actually popped from the
queue. Parsing and error allocation preserve the original queue heads. -/
inductive Serviced (δ : Dispatch) (r : Realm) (files : Directory) :
    Cache → Heap → Heap → Cache → List Response → Prop where
  | done (prior : Sourced δ r files cache) (jobs : Waiters.Timers.Service δ r h f)
      (stop : pick files f = none) : Serviced δ r files cache h f cache []
  | next (prior : Sourced δ r files cache) (jobs : Waiters.Timers.Service δ r h mid)
      (queued : pick files mid = some req)
      (loaded : Resolution δ r req cache mid after updated)
      (action : Delivery δ r mid req after res)
      (saved : Cached updated req.name res)
      (rest : Serviced δ r files updated after f last events) :
      Serviced δ r files cache h f last (⟨req.target,req.name,res⟩ :: events)

theorem Serviced.log (path : Serviced δ r files cache h f last events) :
    Log δ r files cache h f last events := by
  induction path with
  | done prior jobs stop => exact .done prior jobs stop
  | next prior jobs queued loaded action saved _ ih =>
    obtain ⟨_,resumed⟩ := action.resumed
    exact .next prior jobs queued (head queued) loaded resumed saved ih

theorem serviced_iff (parsing : PreservesInputs δ r) :
    History δ r files cache h f last ↔ ∃ events, Serviced δ r files cache h f last events := by
  constructor
  · intro history
    induction history with
    | done prior jobs stop => exact ⟨_,.done prior jobs stop⟩
    | next prior jobs queued _ loaded _ _ ih =>
      obtain ⟨_,tail⟩ := ih
      obtain ⟨_,action,saved⟩ := loaded.delivery (head queued) parsing
      exact ⟨_,.next prior jobs queued loaded action saved tail⟩
  · rintro ⟨_,path⟩
    exact recorded.mpr ⟨_,path.log⟩

end Ecma262.Runtime.Runner.Deferred
