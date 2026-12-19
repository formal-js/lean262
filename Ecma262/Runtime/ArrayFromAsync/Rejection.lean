module

public import Ecma262.Runtime.ArrayFromAsync.Public
public import Ecma262.Runtime.AsyncFunctionAuditSettlement

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayFromAsync
open WeakConstructors (active enter)
open PromiseAudit (initial Installed)
open PromiseAudit.States (Available Pair Spent factory capAt Extends vacant hasState delivered)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {r caller : Realm} {h : Heap} {i k j : Nat}
  {opts : ScriptSyntax.Options} {fn : ObjectId} {args : List Value}

theorem invalid (δ : Dispatch) (r : Realm) (h : Heap) (ctor : Value)
    (null : argument args 1 = .null) :
    Runs δ h (job r ctor args) h (.error (.fault .typeError)) := by
  unfold job
  rw [null]
  exact .done

theorem prepared_capability (promises : Installed r h i) (clear : RealmStages.Clear ⟨h,k⟩)
    (free : vacant h j) (fn : ObjectId) :
    ∃ m, Runs (ecmaDispatch caller opts) (enter h r fn) (newIntrinsicCapability r) m (.ok (capAt k)) ∧
      m.contexts.head? = some (active r fn) ∧ m.rejectionEvents = h.rejectionEvents ∧
      m.promiseJobs = h.promiseJobs ∧ m.objects ⟨k+1⟩ = some (initial r.promiseProto) ∧
      Pair r m ⟨j+1⟩ ⟨k+2⟩ ⟨k+3⟩ ∧ Available m ⟨j+1⟩ ⟨k+1⟩ ∧ m.objects ⟨k+4⟩ = none ∧
      Extends h m ∧ RealmStages.Clear ⟨m,k+4⟩ ∧ m.contexts = (enter h r fn).contexts ∧
      m.nextSuspension = h.nextSuspension ∧ m.generatorAwaits = h.generatorAwaits ∧
      m.suspensions = h.suspensions := by
  have ready : Extends h (enter h r fn) := ⟨fun _ _ live => live,fun _ _ live => live⟩
  obtain ⟨made,ex,pending,pair,valid,space,_,jobs⟩ :=
    factory (caller := caller) (opts := opts) (ready.installed promises) (k := k) (j := j)
      (fun o high => clear o high) (fun id high => free id high)
  exact ⟨_,made,rfl,rfl,jobs,pending,pair,valid,space _ (Nat.le_refl _),
    ready.trans ex,space,rfl,rfl,rfl,rfl⟩

/-- A fully dispatched rejection. Construction of the promise, creation
of the native TypeError, invocation of the reject function and rejection
tracking are all real executions. No run is assumed of any of these. -/
theorem null_rejects (array : ArrayFrom.Installed r h) (promises : Installed r h i)
    (clear : RealmStages.Clear ⟨h,k⟩) (free : vacant h j) (ctor : Value)
    (null : argument args 1 = .null) :
    ∃ f, Runs (ecmaDispatch caller opts) h
      (ArrayFrom.publicCall r (lit "fromAsync") ctor args) f (.ok (.object ⟨k+1⟩)) ∧
      hasState f ⟨k+1⟩ (.rejected (.object ⟨k+4⟩)) ∧ Spent f ⟨j+1⟩ ∧
      f.objects ⟨k+4⟩ = some (errorCell (r.errorProto (.native .typeError))) ∧
      f.rejectionEvents = h.rejectionEvents ++ [(⟨k+1⟩,false)] ∧
      f.promiseJobs = h.promiseJobs ∧ f.contexts = h.contexts := by
  obtain ⟨fn,link⟩ := array.methods .fromAsync
  obtain ⟨m,made,top,events,jobs,pending,pair,valid,fresh,_⟩ :=
    prepared_capability (caller := caller) (opts := opts) promises clear free fn
  let ctx := active r fn
  let body := {m with contexts := ctx :: m.contexts}
  let err := errorCell (r.errorProto (.native .typeError))
  let changed := body.set ⟨k+4⟩ err
  let back := m.set ⟨k+4⟩ err
  let last := delivered r back ⟨k+1⟩ ⟨j+1⟩ true (.object ⟨k+4⟩)
  have extendsObjects : Extends m back := Ecma262.Runtime.PromiseAudit.States.Extends.add fresh err
  have still : Pair r back ⟨j+1⟩ (capAt k).resolve (capAt k).reject :=
    ⟨extendsObjects.thenCode pair.resolve,extendsObjects.thenCode pair.reject⟩
  obtain ⟨sent,rejected,spent,_,same⟩ := AsyncFunctionAudit.settlement
    (caller := caller) (opts := opts) (cap := capAt k) still
    (extendsObjects.1 _ _ pending) (extendsObjects.2 _ _ valid) (.thrown (.object ⟨k+4⟩))
    (by intro bad; contradiction)
  have events' : last.rejectionEvents = h.rejectionEvents ++ [(⟨k+1⟩,false)] := by
    change m.rejectionEvents ++ _ = _
    rw [events]; rfl
  obtain ⟨cell,flag,obj,state⟩ := rejected
  refine ⟨{last with contexts := h.contexts},?_,⟨cell,flag,obj,state⟩,spent,?_,events',same.trans jobs,rfl⟩
  · exact reject_body (ctx := ctx) (t := changed) (f := last) (cap := capAt k)
      array link made top (invalid _ _ body _ null) (.step (.alloc fresh) .done) sent
  · have ne : (⟨k+4⟩ : ObjectId) ≠ ⟨k+1⟩ := by intro eq; cases eq
    exact (Heap.get_other _ _ _ _ ne).trans (Heap.get_set ..)

end Ecma262.Runtime.ArrayFromAsync
