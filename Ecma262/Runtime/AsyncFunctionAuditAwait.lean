module

public import Ecma262.Runtime.AsyncFunctionAuditSettlement
public import Ecma262.Runtime.HostLayer.Rejections

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AsyncFunctionAudit
open PromiseAudit PromiseAudit.States HostLayer

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r caller : Realm} {h f : Heap} {o fn : ObjectId}
    {opts : ScriptSyntax.Options} {s : PromiseState}
    {v : Value} {i k j : Nat} {reject : Bool}

/-- The inherited constructor lookup is still observable even when
PromiseResolve can return the original object. -/
theorem same_promise (live : Installed r h i) (cell : h.objects o = some (plain r s)) :
    Runs (ecmaDispatch caller opts) h (promiseResolve r r.promiseConstructor (.object o))
      h (.ok o) := by
  let k := key "constructor"
  have read : Runs (ecmaDispatch caller opts) h (get o k) h (.ok (.object r.promiseConstructor)) := by
    refine .step (.invoke cell (body := ordinaryGet o k (.object o)) rfl ?_) .done
    refine .step (.invoke cell (body := .done none) rfl .done) ?_
    refine .step (.invoke cell (body := .done (some r.promiseProto)) rfl .done) ?_
    refine .step (.invoke live.proto (body := ordinaryGet r.promiseProto k (.object o)) rfl ?_) .done
    exact .step (.invoke live.proto (body := .done ((inherited r i).base.own k)) rfl .done) .done
  unfold promiseResolve
  apply Runs.bind_normal (a := true) (h' := h) (.step (.read cell) .done)
  apply Runs.bind_normal (a := o) (h' := h) .done
  apply Runs.bind_normal read
  simp only [ite_true]
  exact .done

def handler (k : Nat) (side : Bool) : ObjectId := if side then ⟨k+1⟩ else ⟨k⟩

def continuation (k : Nat) (side : Bool) : PromiseReaction :=
  ⟨none,side,some ⟨handler k side,none⟩⟩

private theorem enqueue_resume {op : Builtin} (code : Code r h fn op) (side : Bool) (v : Value) :
    let react : PromiseReaction := ⟨none,side,some ⟨fn,none⟩⟩
    Runs (ecmaDispatch caller opts) h (enqueueReaction r react v)
      (Fields.posted h (.reaction react v) (some r)) (.ok ()) := by
  obtain ⟨_,found,_,owner,_⟩ := code.live
  exact Fields.reaction (jobOwner found owner)

structure Registered (r : Realm) (h f : Heap) (o : ObjectId) (k : Nat) (reject : Bool)
    (v : Value) : Prop where
  code : ∀ side, Code r f (handler k side) (.promiseClosure (.resume h.nextSuspension side))
  job : f.promiseJobs = h.promiseJobs ++
    [⟨.reaction (continuation k reject) v,some r,getActiveScriptOrModule h.contexts⟩]
  handled : ∃ c, f.objects o = some c ∧ c.promise = some ⟨outcome reject v,true⟩
  events : f.rejectionEvents =
    if reject then h.rejectionEvents ++ [(o,true)] else h.rejectionEvents
  contexts : f.contexts = h.contexts
  objects : ∀ x c, x ≠ o → h.objects x = some c → f.objects x = some c
  records : f.promiseRecords = h.promiseRecords
  suspended : f.suspensions = h.suspensions
  next : f.nextSuspension = h.nextSuspension + 1
  generators : f.generatorAwaits = h.generatorAwaits

/-- With the default host, awaiting a settled pristine intrinsic promise
allocates two fresh one-argument callbacks. Exactly one reaction is queued.
The handled flag is set for both outcomes. -/
theorem register (live : Installed r h i) (cell : h.objects o = some (plain r (outcome reject v)))
    (clear : RealmStages.Clear ⟨h,k⟩) :
    ∃ f, Runs (ecmaDispatch caller opts) h (Interfaces.prepareAwait r (.object o))
      f (.ok h.nextSuspension) ∧ Registered r h f o k reject v := by
  let δ := ecmaDispatch caller opts
  let n := h.nextSuspension
  let start := {h with nextSuspension := n+1}
  let first := close start r ⟨k⟩ (.resume n false) 1
  let second := close first r ⟨k+1⟩ (.resume n true) 1
  let s := outcome reject v
  let a : JobCallback := ⟨⟨k⟩,none⟩
  let b : JobCallback := ⟨⟨k+1⟩,none⟩
  let mid := Rejections.handleStart second o ⟨s,false⟩
  let last := Fields.posted mid (.reaction (continuation k reject) v) (some r)
  let final := last.set o (Rejections.marked (plain r s) s none (some a) (some b))
  have free : start.objects ⟨k⟩ = none := clear _ (Nat.le_refl _)
  have next : first.objects ⟨k+1⟩ = none :=
    (unchanged _ _ _ _ _ (by simp : (⟨k+1⟩ : ObjectId) ≠ ⟨k⟩)).trans (clear _ (by simp))
  have ex : Extends first second := Extends.closure next _ _ _
  have keep : Extends h second :=
    (show Extends h start from ⟨fun _ _ x => x,fun _ _ x => x⟩).trans
      ((Extends.closure free _ _ _).trans ex)
  have found : second.objects o = some (plain r s) := keep.1 _ _ cell
  have yes : Code r second ⟨k⟩ (.promiseClosure (.resume n false)) :=
    ex.thenCode (closure_entry (PromiseAudit.closed _ _ _ _ _)).code
  have no : Code r second ⟨k+1⟩ (.promiseClosure (.resume n true)) :=
    (closure_entry (PromiseAudit.closed _ _ _ _ _)).code
  have handlers (side : Bool) :
      Code r second (handler k side) (.promiseClosure (.resume n side)) := by
    cases side
    · exact yes
    · exact no
  have different (x : ObjectId) (ne : x ≠ o) : final.objects x = second.objects x := by
    unfold final
    rw [Heap.get_other _ _ _ _ ne]
    cases reject <;> rfl
  have scheduled : Rejections.schedule δ r mid last s none (some a) (some b) := by
    apply (show Runs δ mid (enqueueReaction r (continuation k reject) v) last (.ok ()) →
      Rejections.schedule δ r mid last s none (some a) (some b) from by cases reject <;> exact id)
    exact enqueue_resume (preserve (handlers reject) (by cases reject <;> rfl)) reject v
  refine ⟨final,Rejections.prepared_iff.mpr ⟨o,second,⟨s,false⟩,h,first,⟨k⟩,second,⟨k+1⟩,
    second,some a,some b,plain r s,same_promise live cell,rfl,
    create_closure _ _ _ free,create_closure _ _ _ next,States.callback yes,States.callback no,
    found,rfl,last,scheduled,rfl,rfl⟩,?_⟩
  refine ⟨fun side => preserve (handlers side) (different _ (away (handlers side) found)),?_,
    ⟨_,Heap.get_set ..,?_⟩,?_,?_,fun x c ne old => (different x ne).trans (keep.1 x c old),
    ?_,?_,?_,?_⟩
  all_goals cases reject <;> rfl

end Ecma262.Runtime.AsyncFunctionAudit
