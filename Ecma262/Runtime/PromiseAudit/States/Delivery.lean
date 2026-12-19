module

public import Ecma262.Runtime.PromiseAudit.States.Settlement

@[expose] public section

namespace Ecma262.Runtime.PromiseAudit.States
open HostLayer

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {h : Heap} {r caller : Realm} {o fn : ObjectId} {id : RecordId}
    {opts : ScriptSyntax.Options} {k j : Nat} {reject : Bool} {v : Value}

def outcome (reject : Bool) (v : Value) :=
  if reject then PromiseState.rejected v else .fulfilled v

def delivered (r : Realm) (h : Heap) (o : ObjectId) (id : RecordId) (reject : Bool) (v : Value) :=
  let changed := (store h id (.once none)).set o (plain r (outcome reject v))
  if reject then Rejections.event changed o .reject else changed

/-- An object used for fulfillment must undergo a new observable lookup
of then on the forwarding path. All rejection reasons and all primitive
fulfillments are independent of such a lookup. -/
def Direct (reject : Bool) (v : Value) := reject = false → ∀ o, v ≠ .object o

theorem delivered_at (r : Realm) (h : Heap) (o : ObjectId) (id : RecordId)
    (reject : Bool) (v : Value) :
    let f := delivered r h o id reject v
    f.objects o = some (plain r (outcome reject v)) ∧ Spent f id ∧
      (∀ x, x ≠ o → f.objects x = h.objects x) ∧
      (∀ key, key ≠ id → f.promiseRecords key = h.promiseRecords key) ∧
      f.promiseJobs = h.promiseJobs ∧ f.contexts = h.contexts := by
  intro f
  cases reject <;> refine ⟨Heap.get_set _ _ _,stored _ _ _,
    fun _ ne => Heap.get_other _ _ _ _ ne,?_,rfl,rfl⟩
  all_goals
    intro key ne
    change (store h id (.once none)).promiseRecords key = _
    simp only [store,ite_eq_right ne]

theorem send (code : Code r h fn (.promiseClosure (.resolve id reject)))
    (live : h.objects o = some (initial r.promiseProto)) (valid : Available h id o)
    (direct : Direct reject v) :
    Runs (ecmaDispatch caller opts) h (call (.object fn) .undefined [v])
      (delivered r h o id reject v) (.ok .undefined) := by
  let pre := store (entered r fn h) id (.once none)
  have source : pre.objects o = some (initial r.promiseProto) := live
  cases reject
  · have normal : Runs (ecmaDispatch caller opts) pre (fulfillPromise r o v)
        (pre.set o (plain r (.fulfilled v))) (.ok ()) :=
      (Rejections.fulfill_iff source (fs := []) (rs := []) (flag := false) rfl).mpr .done
    have same : resolvePromiseValue r o v = fulfillPromise r o v := by
      cases v <;> try rfl
      exact False.elim (direct rfl _ rfl)
    have step : Runs (ecmaDispatch caller opts) pre (resolvePromiseValue r o v)
        (pre.set o (plain r (.fulfilled v))) (.ok ()) := same.symm ▸ normal
    exact attempt code valid .undefined v [] step
  · have step : Runs (ecmaDispatch caller opts) pre (rejectPromise r o v)
        (Rejections.event (pre.set o (plain r (.rejected v))) o .reject) (.ok ()) :=
      (Rejections.reject_iff source (fs := []) (rs := []) (flag := false) rfl).mpr .done
    exact attempt code valid .undefined v [] step

end Ecma262.Runtime.PromiseAudit.States
