module

public import Ecma262.Runtime.AsyncFromSyncAudit.Prototype

@[expose] public section

namespace Ecma262.Runtime.AsyncFromSyncAudit
open PromiseAudit PromiseAudit.States HostLayer
open Enumeration (publish hasDone)
open RealmStages (Clear)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-- The two resolving functions are the live pair for the fresh pending
promise. Their shared record still holds the promise. -/
structure Cap (r : Realm) (h : Heap) (cap : PromiseCapability) (id : RecordId) : Prop where
  pending : h.objects cap.promise = some (initial r.promiseProto)
  pair : Pair r h id cap.resolve cap.reject
  openPair : Available h id cap.promise

variable {δ : Dispatch} {h mid f : Heap} {r caller : Realm} {fn obj : ObjectId}
    {opts : ScriptSyntax.Options} {cap : PromiseCapability} {id : RecordId}
    {i j k : Nat} {v : Value} {done : Bool}

theorem Cap.keep (a : Cap r h cap id) (e : Extends h f) : Cap r f cap id :=
  ⟨e.1 _ _ a.pending,same_code e.1 a.pair,e.2 _ _ a.openPair⟩

theorem prepare (live : PromiseAudit.Installed r h i) (clear : Clear ⟨h,k⟩)
    (free : vacant h j) (fn : ObjectId) :
    let f := finish r (entered r fn h) k j
    Extends h f ∧ Cap r f (capAt k) ⟨j+1⟩ ∧ Clear ⟨f,k+4⟩ ∧ vacant f (j+2) ∧
      f.promiseJobs = h.promiseJobs := by
  intro f
  have enter : Extends h (entered r fn h) := ⟨fun _ _ t => t,fun _ _ t => t⟩
  obtain ⟨_,ext,cell,pair,valid,room,more,jobs⟩ :=
    factory (caller := r) (opts := {}) (k := k) (j := j) (enter.installed live) clear free
  exact ⟨enter.trans ext,⟨cell,pair,valid⟩,room,more,jobs⟩

theorem Cap.reject (a : Cap r h cap id) (value : Value) :
    Runs (ecmaDispatch caller opts) h (call (.object cap.reject) .undefined [value])
      (delivered r h cap.promise id true value) (.ok .undefined) :=
  send a.pair.reject a.pending a.openPair (by intro bad;contradiction)

theorem Cap.typeError (a : Cap r h cap id) (free : h.objects obj = none) :
    let mid := h.set obj (errorCell (r.errorProto (.native .typeError)))
    let last := delivered r mid cap.promise id true (.object obj)
    Runs (ecmaDispatch caller opts) h (thrownValue r (.fault .typeError)) mid (.ok (.object obj)) ∧
    Runs (ecmaDispatch caller opts) mid (call (.object cap.reject) .undefined [.object obj])
      last (.ok .undefined) ∧ last.objects obj = some (errorCell (r.errorProto (.native .typeError))) ∧
    last.objects cap.promise = some (plain r (.rejected (.object obj))) := by
  intro mid last
  have ready : Cap r mid cap id := a.keep (Extends.add free _)
  have frame := delivered_at r mid cap.promise id true (.object obj)
  exact ⟨.step (.alloc free) .done,ready.reject _,(frame.2.2.1 _
    (ContainerIterators.decidedFresh free a.pending).symm).trans (h.get_set _ _),frame.1⟩

theorem publish_extends (free : h.objects obj = none) (r : Realm) (v : Value) (done : Bool) :
    Extends h (publish r h obj v done) := by
  refine ⟨?_,fun _ _ t => t⟩
  intro z c seen
  exact ContainerIterators.published free seen _ _ _

/-- A normal prototype chain with no then property. Arbitrary earlier
properties of Object.prototype need not be absent. -/
structure NoThen (r : Realm) (h : Heap) : Prop where
  live : ∃ c, h.objects r.objectProto = some c ∧ c.flavor = .ordinary ∧ c.typedArray = none ∧
    c.base.own (key "then") = none ∧ c.base.prototype = none

theorem NoThen.keep (p : NoThen r h) (ext : Extends h f) : NoThen r f := by
  obtain ⟨c,seen,rest⟩ := p.live
  exact ⟨c,ext.1 _ _ seen,rest⟩

theorem NoThen.read (p : NoThen r h) (cell : h.objects obj = some (hasDone r v done)) :
    Runs (ecmaDispatch caller opts) h (get obj (key "then")) h (.ok .undefined) := by
  obtain ⟨c,live,kind,typed,absent,parent⟩ := p.live
  let k := key "then"
  have dispatch : ∀ {α} (m : Method α), (ecmaDispatch caller opts).body h.contexts r.objectProto c m =
      ordinaryBody r.objectProto c m := by
    intro α m
    simp only [ecmaDispatch,runtimeDispatch,kind,typed,objectDispatch]
    rfl
  refine .step (.invoke cell (body := ordinaryGet obj k (.object obj)) rfl ?_) .done
  refine .step (.invoke cell (body := .done none) rfl .done) ?_
  refine .step (.invoke cell (body := .done (some r.objectProto)) rfl .done) ?_
  refine .step (.invoke live (body := ordinaryGet r.objectProto k (.object obj)) (dispatch _) ?_) .done
  refine .step (.invoke live (body := .done none) ?_ .done) ?_
  · rw [dispatch];simp [ordinaryBody,k,absent]
  refine .step (.invoke live (body := .done none) ?_ .done) .done
  rw [dispatch];simp [ordinaryBody,parent]

/-- Resolving with the newly-created iterator result still looks up
then. The concrete direct fulfillment needs the prototype hypothesis. -/
theorem Cap.resolveResult (a : Cap r h cap id) (p : NoThen r h)
    (cell : h.objects obj = some (hasDone r v done)) (diff : obj ≠ cap.promise) :
    Runs (ecmaDispatch caller opts) h (call (.object cap.resolve) .undefined [.object obj])
      (delivered r h cap.promise id false (.object obj)) (.ok .undefined) := by
  let pre := store (entered r cap.resolve h) id (.once none)
  have ok : NoThen r pre := by
    obtain ⟨c,live,rest⟩ := p.live
    exact ⟨c,live,rest⟩
  have read := NoThen.read (caller := caller) (opts := opts) (obj := obj) ok cell
  have live : pre.objects cap.promise = some (initial r.promiseProto) := a.pending
  let post := pre.set cap.promise (plain r (.fulfilled (.object obj)))
  have settle : Runs (ecmaDispatch caller opts) pre (fulfillPromise r cap.promise (.object obj))
      post (.ok ()) :=
    (Rejections.fulfill_iff live (fs := []) (rs := []) (flag := false) rfl).mpr .done
  have resolve : Runs (ecmaDispatch caller opts) pre (resolvePromiseValue r cap.promise (.object obj))
      post (.ok ()) := by
    unfold resolvePromiseValue
    simp only [Value.sameValue,decide_eq_true_eq,Value.object.injEq,diff,ite_false]
    apply Runs.bind_normal read.capture
    exact settle
  exact attempt a.pair.resolve a.openPair .undefined _ [] resolve

end Ecma262.Runtime.AsyncFromSyncAudit
