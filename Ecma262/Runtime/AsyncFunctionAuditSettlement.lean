module

public import Ecma262.Runtime.AsyncFunctionAuditSuspension
public import Ecma262.Runtime.PromiseAudit.States.Delivery

@[expose] public section

namespace Ecma262.Runtime.AsyncFunctionAudit
open PromiseAudit PromiseAudit.States

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {δ : Dispatch} {r caller : Realm} {h f mid : Heap} {fn other : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {ctx : ExecutionContext} {cap : PromiseCapability} {body : Statement}
    {v : Value} {i k j : Nat} {reject : Bool} {id : RecordId} {result : Completion}

/-- The optimized invoke in asyncSettlement is equivalent to the specified
Call on either member of the original intrinsic resolving pair. -/
theorem call_iff (pair : Pair r h id cap.resolve cap.reject) (side : Bool) (v : Value) :
    Runs δ h (call (.object (callback cap side)) .undefined [v]) f out ↔
      Runs δ h (invoke (callback cap side) (.call .undefined [v])) f out := by
  cases side
  · obtain ⟨_,live,_,_,ok⟩ := pair.resolve.live
    exact callable live ok _ _
  · obtain ⟨_,live,_,_,ok⟩ := pair.reject.live
    exact callable live ok _ _

theorem settlement (pair : Pair r h id cap.resolve cap.reject)
    (live : h.objects cap.promise = some (initial r.promiseProto)) (valid : Available h id cap.promise)
    (side : Exit result reject v) (direct : Direct reject v) :
    let final := delivered r h cap.promise id reject v
    Runs (ecmaDispatch caller opts) h (asyncSettlement cap result) final (.ok .undefined) ∧
      hasState final cap.promise (outcome reject v) ∧ Spent final id ∧
      final.contexts = h.contexts ∧ final.promiseJobs = h.promiseJobs := by
  intro final
  have code : Code r h (callback cap reject) (.promiseClosure (.resolve id reject)) := by
    cases reject
    · exact pair.resolve
    · exact pair.reject
  obtain ⟨state,spent,_,_,jobs,stack⟩ := delivered_at r h cap.promise id reject v
  refine ⟨?_,⟨_,false,state,rfl⟩,spent,stack,jobs⟩
  rw [side.selected,← call_iff (cap := cap) pair]
  exact send code live valid direct

/-- Resolving an object is not generally fulfillment. For an actual
pending intrinsic promise the executable resolution enqueues a thenable
job, consumes the original pair and keeps the outer promise pending. -/
theorem adoption (live : Installed r h i) (pair : Pair r h id cap.resolve cap.reject)
    (valid : Available h id cap.promise) (pending : h.objects cap.promise = some (initial r.promiseProto))
    (also : h.objects other = some (initial r.promiseProto)) (distinct : other ≠ cap.promise) :
    let final := adopting r id cap.promise other cap.resolve i h
    Runs (ecmaDispatch caller opts) h (asyncSettlement cap (.returnValue (.object other)))
      final (.ok .undefined) ∧
    Handoff (ecmaDispatch caller opts) r id cap.promise other cap.resolve ⟨⟨i+11⟩,none⟩ h final ∧
    hasState final cap.promise (.pending [] []) ∧ Locked final id (.pending [] []) := by
  obtain ⟨run,_,outer,_,_,_,locked,_⟩ :=
    adopt (caller := caller) (opts := opts) live pair valid pending also distinct
  exact ⟨(call_iff (cap := cap) pair false _).mp run.invoked,run,outer,locked⟩

def evaluate (r : Realm) (init : Program Unit) (stmt : Statement) : Program Value := do
  let cap ← newIntrinsicCapability r
  startAsyncBody r cap init stmt

theorem eval_body (r : Realm) (fn : ObjectId) (s : FunctionSlots) (code : FunctionCode)
    (args : List Value) :
    evaluateAsyncFunctionBody r fn s code args =
      evaluate r (functionDeclarationInstantiation r fn s code args) (task r s code) := rfl

/-- Concrete capability, context copy and callback dispatch. No assumption
about the function's caller, and normal statement values are discarded.
The generated promise has no external reactions in this run. -/
theorem immediate (live : Installed r h i) (clear : RealmStages.Clear ⟨h,k⟩)
    (free : vacant h j) (top : h.contexts.head? = some ctx)
    (side : Exit result reject v) (direct : Direct reject v) :
    let final := delivered r (finish r h k j) ⟨k+1⟩ ⟨j+1⟩ reject v
    Runs (ecmaDispatch caller opts) h (evaluate r (.done ()) (.done result))
      final (.ok (.object ⟨k+1⟩)) ∧
    hasState final ⟨k+1⟩ (outcome reject v) ∧ Spent final ⟨j+1⟩ ∧
    final.contexts = h.contexts ∧ final.promiseJobs = h.promiseJobs := by
  intro final
  obtain ⟨create,_,pending,pair,valid,_,_,jobs⟩ := factory (caller := caller) (opts := opts) live clear free
  obtain ⟨settle,state,spent,same,keep⟩ :=
    settlement (caller := caller) (opts := opts) (cap := capAt k) pair pending valid side direct
  refine ⟨Runs.bind_normal create ((start_iff ..).mpr ⟨.inl ⟨_,ctx,.done,top,?_⟩,rfl⟩),
    state,spent,same,keep.trans jobs⟩
  exact .finish .done settle

/-- A failing parameter initializer rejects before any body steps, even
if the body would itself suspend, throw, or diverge. -/
theorem failed_parameter (live : Installed r h i) (clear : RealmStages.Clear ⟨h,k⟩)
    (free : vacant h j) (reason : Value) (stmt : Statement) :
    let final := delivered r (finish r h k j) ⟨k+1⟩ ⟨j+1⟩ true reason
    Runs (ecmaDispatch caller opts) h (evaluate r (.fail (.thrown reason)) stmt)
      final (.ok (.object ⟨k+1⟩)) ∧
    hasState final ⟨k+1⟩ (.rejected reason) ∧ Spent final ⟨j+1⟩ ∧
    final.rejectionEvents = h.rejectionEvents ++ [(⟨k+1⟩,false)] := by
  intro final
  obtain ⟨create,_,pending,pair,valid,_⟩ := factory (caller := caller) (opts := opts) live clear free
  obtain ⟨state,spent,_⟩ := delivered_at r (finish r h k j) ⟨k+1⟩ ⟨j+1⟩ true reason
  refine ⟨Runs.bind_normal create ((start_iff ..).mpr ⟨.inr ⟨_,_,_,_,.undefined,.done,.done,?_⟩,rfl⟩),
    ⟨_,false,state,rfl⟩,spent,rfl⟩
  exact send pair.reject pending valid (by intro bad; contradiction)

end Ecma262.Runtime.AsyncFunctionAudit
