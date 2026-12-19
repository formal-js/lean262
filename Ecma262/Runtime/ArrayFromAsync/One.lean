module

public import Ecma262.Runtime.ArrayFromAsync.Rejection
public import Ecma262.Runtime.AsyncFunctionAuditAwait

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayFromAsync.One
open ReferenceRecords
open StandardConstructors.Generic (inserted inserted_props asReceiver readOwn)
open PromiseAudit (initial Installed Code)
open PromiseAudit.States (Available Pair factory capAt Extends vacant plain outcome)
open WeakConstructors (active enter)
open AsyncFunctionAudit (save register continuation handler)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2200

variable {r caller : Realm} {h : Heap} {i k j : Nat}
  {opts : ScriptSyntax.Options} {fn input dest o : ObjectId} {v : Value} {reject : Bool}
local notation "dispatch" => ecmaDispatch caller opts

private theorem symbol (found : h.objects input = some (inserted v)) (sym : SymbolId) :
    method dispatch input (.get (.sym sym) (.object input)) h h (.ok .undefined) := by
  have absent : (inserted v).base.own (.sym sym) = none := by
    simp [inserted,StandardConstructors.Generic.lengthCell,StandardConstructors.Generic.indexed,
      StandardConstructors.Generic.sized,Ordinary.put,Ordinary.create,lengthKey,key]
  refine ⟨_,ordinaryGet input (.sym sym) (.object input),found,rfl,?_⟩
  refine .step (.invoke found (body := .done ((inserted v).base.own (.sym sym))) rfl .done) ?_
  rw [absent]
  exact .step (.invoke found (body := .done none) rfl .done) .done

theorem source_one (found : h.objects input = some (inserted v))
    (fresh : h.objects dest = none) :
    setup dispatch r .undefined (.object input) .undefined h
      (h.set dest (ArrayInstances.initial r 1)) (.ok (.arrayLike dest input 1)) := by
  have get : source dispatch r (.object input) h h (.ok none) := by
    apply source_array_like.mpr
    refine ⟨h,followed_ok.mpr ⟨h,input,⟨rfl,rfl⟩,followed_ok.mpr
      ⟨h,.undefined,symbol found _,rfl,rfl⟩⟩,followed_ok.mpr ⟨h,input,⟨rfl,rfl⟩,
      followed_ok.mpr ⟨h,.undefined,symbol found _,rfl,rfl⟩⟩⟩
  have snapshot : ArrayPublic.receiver dispatch r (.object input) h h (.ok (input,1)) := by
    rw [←ArrayPublic.run_receiver]
    exact asReceiver found rfl rfl (inserted_props v).1 (by decide) r
  have target : ArrayFrom.target dispatch r .undefined (some 1) h
      (h.set dest (ArrayInstances.initial r 1)) (.ok dest) :=
    followed_ok.mpr ⟨h,false,⟨rfl,rfl⟩,dest,fresh,rfl,rfl⟩
  exact followed_ok.mpr ⟨h,(),⟨rfl,rfl⟩,followed_ok.mpr ⟨h,none,get,followed_ok.mpr
    ⟨_,_,snapshot,followed_ok.mpr ⟨_,_,target,rfl,rfl⟩⟩⟩⟩

private theorem index_read (found : h.objects input = some (inserted v)) :
    RegExpReplaceAudit.readKey dispatch input (key "0") h h (.ok v) := by
  rw [RegExpReplaceAudit.readKey,←run_invoke]
  exact readOwn found rfl rfl (inserted_props v).2

def returnTo (r : Realm) (dest input : ObjectId) (ans : Outcome Value) :=
  task r (afterGet r dest input .undefined .undefined 1 0 (key "0") [] ans)

/-- A concrete parked continuation, the still unspent pair of resolving
functions, and the actual code for the selected reaction. -/
structure Waiting (r : Realm) (h : Heap) (input : ObjectId) (k j n : Nat) (reject : Bool)
    (ctx : ExecutionContext) : Prop where
  paused : h.suspensions n = some ⟨ctx,capAt k,returnTo r ⟨k+4⟩ input⟩
  ordinary : h.generatorAwaits n = none
  code : Code r h (handler (k+5) reject) (.promiseClosure (.resume n reject))
  pending : h.objects ⟨k+1⟩ = some (initial r.promiseProto)
  pair : Pair r h ⟨j+1⟩ ⟨k+2⟩ ⟨k+3⟩
  valid : Available h ⟨j+1⟩ ⟨k+1⟩
  unwritten : h.objects ⟨k+4⟩ = some (ArrayInstances.initial r 1)

private theorem freshArray (r : Realm) (free : h.objects dest = none) :
    Extends h (h.set dest (ArrayInstances.initial r 1)) := by
  refine ⟨?_,fun _ _ live => live⟩
  intro o c live
  have ne : o ≠ dest := by rintro rfl; rw [free] at live; contradiction
  exact (Heap.get_other _ _ _ _ ne).trans live

/-- Borrow the installed Array.fromAsync with a nonconstructor receiver,
an ordinary one-element array-like input and one already settled promise.
Even here the array is allocated but unwritten at public return, and
the *outer* promise is pending. Exactly one reaction has been enqueued. -/
theorem suspend (array : ArrayFrom.Installed r h) (link : ArrayFrom.Link r h .fromAsync fn)
    (promises : Installed r h i)
    (sourceCell : h.objects input = some (inserted (.object o)))
    (promiseCell : h.objects o = some (plain r (outcome reject v)))
    (clear : RealmStages.Clear ⟨h,k⟩) (free : vacant h j)
    (fresh : h.suspensions h.nextSuspension = none)
    (ordinary : h.generatorAwaits h.nextSuspension = none) :
    ∃ f, Runs dispatch h (ArrayFrom.publicCall r (lit "fromAsync") .undefined [.object input])
          f (.ok (.object ⟨k+1⟩)) ∧
      Waiting r f input k j h.nextSuspension reject (active r fn) ∧
      f.promiseJobs = h.promiseJobs ++
        [⟨.reaction (continuation (k+5) reject) v,some r,getActiveScriptOrModule h.contexts⟩] ∧
      f.contexts = h.contexts ∧ f.nextSuspension = h.nextSuspension + 1 ∧
      f.rejectionEvents = if reject then h.rejectionEvents ++ [(o,true)] else h.rejectionEvents := by
  obtain ⟨m,made,top,events,jobs,pending,pair,valid,vacant,ex,space,stack,n,g,s⟩ :=
    prepared_capability (caller := caller) (opts := opts) promises clear free fn
  let ctx := active r fn
  let body := {m with contexts := ctx :: m.contexts}
  let z := body.set ⟨k+4⟩ (ArrayInstances.initial r 1)
  have keep : Extends m z := freshArray r vacant
  have tail : RealmStages.Clear ⟨z,k+5⟩ := by
    intro x high
    change k+5 ≤ x.id at high
    have ne : x ≠ ⟨k+4⟩ := by intro eq; subst x; simp at high
    exact (Heap.get_other _ _ _ _ ne).trans (space x (by change k+4 ≤ x.id; omega))
  have live := (ex.trans keep).installed promises
  have cell := (ex.trans keep).1 _ _ promiseCell
  obtain ⟨mid,ready,info⟩ := register (caller := caller) (opts := opts) live cell tail
  have placed : setup dispatch r .undefined (.object input) .undefined body z
      (.ok (.arrayLike ⟨k+4⟩ input 1)) := source_one (h := body) (v := .object o)
        (ex.1 _ _ sourceCell) vacant
  have paused : Suspends dispatch z (process r .undefined .undefined (.arrayLike ⟨k+4⟩ input 1))
      mid (.awaitAt z.nextSuspension)
      (afterGet r ⟨k+4⟩ input .undefined .undefined 1 0 (key "0") []) := by
    exact get_await (by decide) ⟨lit "0",rfl,by decide +kernel⟩
      (index_read ((ex.trans keep).1 _ _ sourceCell)) ready
  have index : z.nextSuspension = h.nextSuspension := n
  have freeIndex : mid.suspensions z.nextSuspension = none := by
    rw [info.suspended]
    change m.suspensions m.nextSuspension = _
    rwa [s,n]
  obtain ⟨ran,stored,returned,same,queue⟩ :=
    parked (args := [.object input]) (frame := ctx) (ctor := .undefined)
      array link made top placed paused info.contexts freeIndex
  let f := save h mid z.nextSuspension ⟨ctx,capAt k,returnTo r ⟨k+4⟩ input⟩
  have prior (x : ObjectId) (ge : k ≤ x.id) : x ≠ o := by
    intro eq
    subst x
    rw [clear _ ge] at promiseCell
    contradiction
  have preserve {fn : ObjectId} {op : Builtin} (c : Code r m fn op) : Code r f fn op := by
    obtain ⟨_,found,flavor,owner,callable⟩ := c.live
    exact ⟨_,info.objects _ _ (PromiseAudit.States.away (keep.thenCode c) cell)
      (keep.1 _ _ found),flavor,owner,callable⟩
  refine ⟨f,ran,?_,?_,returned,?_,?_⟩
  · rw [←index]
    refine ⟨stored,?_,PromiseAudit.States.preserve (info.code reject) rfl,
      info.objects _ _ (prior _ (by simp)) (keep.1 _ _ pending),
      ⟨preserve pair.resolve,preserve pair.reject⟩,?_,info.objects _ _ (prior _ (by simp))
        (Heap.get_set ..)⟩
    · change mid.generatorAwaits _ = _
      rw [info.generators]
      change m.generatorAwaits m.nextSuspension = _
      rwa [g,n]
    · change mid.promiseRecords _ = _
      rw [info.records]
      exact valid
  · refine info.job.trans ?_
    change m.promiseJobs ++ [⟨_,_,getActiveScriptOrModule (ctx :: m.contexts)⟩] = _
    rw [stack,jobs]
    rfl
  · exact info.next.trans (congrArg Nat.succ n)
  · refine info.events.trans ?_
    change (if reject then m.rejectionEvents ++ [(o,true)] else m.rejectionEvents) = _
    rw [events]

end Ecma262.Runtime.ArrayFromAsync.One
