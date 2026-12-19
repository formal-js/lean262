module

public import Ecma262.Runtime.TemplateSites.Relink
public import Ecma262.Runtime.AsyncFunctionAuditSettlement

@[expose] public section

namespace Ecma262.Runtime.ModuleDisposal
open Grammar AsyncFunctionAudit PromiseAudit PromiseAudit.States
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {caller r : Realm} {opts : ScriptSyntax.Options} {h mid : Heap}
    {ctx : ExecutionContext} {cap : PromiseCapability} {id : RecordId}
    {body : Statement} {result : Completion} {reject : Bool} {v : Value}
    {m : ModuleId} {x : ModuleRecord} {tree : Node} {entries : ModuleSyntax}
    {env : EnvId} {code : ModuleBody.Code} {d : ModuleEnv}

def restored (h mid : Heap) : Heap := {mid with contexts := h.contexts}

/-- Observable frame condition for the last segment of AsyncBlockStart.
In particular, an ordinary object recording disposal, distinct from the
capability's promise, keeps its previous value. -/
structure Frame (mid final : Heap) (promise : ObjectId) : Prop where
  environments : final.envs = mid.envs
  objects : ∀ o, o ≠ promise → final.objects o = mid.objects o
  jobs : final.promiseJobs = mid.promiseJobs
  suspended : final.suspensions = mid.suspensions
  registrations : final.nextSuspension = mid.nextSuspension

theorem finish
    (ran : Runs (ecmaDispatch caller opts) {h with contexts := ctx :: h.contexts}
      body mid (.ok result))
    (pair : Pair r (restored h mid) id cap.resolve cap.reject)
    (live : mid.objects cap.promise = some (initial r.promiseProto))
    (available : Available (restored h mid) id cap.promise)
    (side : Exit result reject v) (direct : Direct reject v) :
    ∃ final, AsyncRun (ecmaDispatch caller opts) h ctx cap body final ∧
      hasState final cap.promise (outcome reject v) ∧ final.contexts = h.contexts ∧
      Frame mid final cap.promise := by
  obtain ⟨sent,state,_,stack,jobs⟩ :=
    settlement (caller := caller) (opts := opts) (cap := cap) pair live available side direct
  have same := (delivered_at r (restored h mid) cap.promise id reject v).2.2.1
  refine ⟨_,.finish ran sent,state,stack,?_,same,jobs,?_,?_⟩ <;> cases reject <;> rfl

theorem Frame.resources {promise : ObjectId} (post : Frame mid final promise)
    (stored : mid.envs env = some (.module d)) (δ : Dispatch) :
    Runs δ final (resourcesOf env) final (.ok d.resources) := by
  rw [← post.environments] at stored
  exact .step (.readEnv stored) (.step .resolve .done)

/-- ExecuteModule in the pinned draft explicitly calls DisposeResources
on the synchronous branch. On the TLA branch, even a nonempty stack can
survive normal fulfillment without an intervening disposal callback.
The premises describe the actual compiled body and fresh resolving pair. -/
theorem execute
    (found : h.modules m = some x) (source : x.code = .source tree entries true)
    (saved : x.context = some ctx) (environment : x.environment = some env)
    (compiled : ModuleBody.compile x.realm tree opts = .ok code)
    (ran : Runs (ecmaDispatch caller opts) {h with contexts := ctx :: h.contexts}
      code.run mid (.ok (.normal value)))
    (stored : mid.envs env = some (.module d)) (registered : resource ∈ d.resources)
    (pair : Pair r (restored h mid) id cap.resolve cap.reject)
    (live : mid.objects cap.promise = some (initial r.promiseProto))
    (available : Available (restored h mid) id cap.promise) :
    ∃ final stack, Runs (ecmaDispatch caller opts) h (executeModule m (some cap) opts) final (.ok ()) ∧
      hasState final cap.promise (.fulfilled .undefined) ∧ final.contexts = h.contexts ∧
      Frame mid final cap.promise ∧
      Runs (ecmaDispatch caller opts) final (resourcesOf env) final (.ok stack) ∧ resource ∈ stack := by
  obtain ⟨_,block,state,stack,frame⟩ :=
    finish (cap := cap) ran pair live available (.normal value) (by intro _ _ eq; cases eq)
  exact ⟨_,_,(TemplateSites.execute_async found source saved environment compiled).mpr block,
    state,stack,frame,frame.resources stored _,registered⟩

end Ecma262.Runtime.ModuleDisposal
