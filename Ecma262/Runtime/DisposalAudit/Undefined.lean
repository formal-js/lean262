module

public import Ecma262.Runtime.DisposalAudit.Public
public import Ecma262.Runtime.AsyncFunctionAuditAwait

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DisposalAudit
open PromiseAudit PromiseAudit.States AsyncFunctionAudit HostLayer RealmStages

set_option maxRecDepth 8192
set_option maxHeartbeats 2900000

variable {r caller : Realm} {h f : Heap} {o fn : ObjectId} {opts : ScriptSyntax.Options}
  {i k j n : Nat} {c : Cell} {s : DisposableSlots}

/-- A resolved primitive (unlike an original promise) needs a fresh
promise of its own. Start from the actual resolution and avoid a second
observable constructor lookup. -/
private theorem enqueue {v : Value}
    (resolved : Runs (ecmaDispatch caller opts) h
      (promiseResolve r r.promiseConstructor v) f (.ok o))
    (fulfilled : f.objects o = some (plain r (.fulfilled v)))
    (space : Clear ⟨f,k⟩) :
    ∃ last, Runs (ecmaDispatch caller opts) h (Interfaces.prepareAwait r v)
      last (.ok f.nextSuspension) ∧ Registered r f last o k false v := by
  let idx := f.nextSuspension
  let reserved := {f with nextSuspension := idx+1}
  let left := close reserved r ⟨k⟩ (.resume idx false) 1
  let both := close left r ⟨k+1⟩ (.resume idx true) 1
  have first : reserved.objects ⟨k⟩ = none := space _ (Nat.le_refl _)
  have second : left.objects ⟨k+1⟩ = none :=
    (unchanged _ _ _ _ _ (by simp : (⟨k+1⟩ : ObjectId) ≠ ⟨k⟩)).trans (space _ (by simp))
  have keep : Extends left both := Extends.closure second _ _ _
  have old : Extends f both :=
    (show Extends f reserved from ⟨fun _ _ x => x,fun _ _ x => x⟩).trans
      ((Extends.closure first _ _ _).trans keep)
  have target := old.1 _ _ fulfilled
  have yes : Code r both ⟨k⟩ (.promiseClosure (.resume idx false)) :=
    keep.thenCode (closure_entry (PromiseAudit.closed _ _ _ _ _)).code
  have no : Code r both ⟨k+1⟩ (.promiseClosure (.resume idx true)) :=
    (closure_entry (PromiseAudit.closed _ _ _ _ _)).code
  let posted := Fields.posted both (.reaction (continuation k false) v) (some r)
  let updated := Rejections.marked (plain r (.fulfilled v)) (.fulfilled v) none
    (some ⟨⟨k⟩,none⟩) (some ⟨⟨k+1⟩,none⟩)
  let last := posted.set o updated
  have job : Runs (ecmaDispatch caller opts) both
      (enqueueReaction r (continuation k false) v) posted (.ok ()) := by
    obtain ⟨_,found,_,owner,_⟩ := yes.live
    exact Fields.reaction (jobOwner found owner)
  refine ⟨last,Rejections.prepared_iff.mpr ⟨o,both,⟨.fulfilled v,false⟩,f,left,⟨k⟩,both,⟨k+1⟩,
    both,some ⟨⟨k⟩,none⟩,some ⟨⟨k+1⟩,none⟩,_,resolved,rfl,create_closure _ _ _ first,
    create_closure _ _ _ second,States.callback yes,States.callback no,target,rfl,posted,job,rfl,rfl⟩,
    ?_,rfl,⟨_,Heap.get_set ..,rfl⟩,rfl,rfl,
    fun x cell ne live => (Heap.get_other posted o x updated ne).trans (old.1 x cell live),
    rfl,rfl,rfl,rfl⟩
  intro side
  cases side
  · exact preserve yes (Heap.get_other posted o _ updated (away yes target))
  · exact preserve no (Heap.get_other posted o _ updated (away no target))

/-- Await(undefined) is executable from the promise intrinsics and
fresh allocation space. The sole new job is for the fulfillment handler.
All previously allocated objects and promise records survive this await. -/
theorem prepare_undefined (promise : Installed r h i) (clear : Clear ⟨h,k⟩) (free : vacant h j) :
    ∃ last, Runs (ecmaDispatch caller opts) h (Interfaces.prepareAwait r .undefined) last
        (.ok h.nextSuspension) ∧
      Extends h last ∧ last.contexts = h.contexts ∧ last.suspensions = h.suspensions ∧
      last.nextSuspension = h.nextSuspension + 1 ∧
      last.generatorAwaits = h.generatorAwaits ∧
      last.promiseJobs = h.promiseJobs ++
        [⟨.reaction (continuation (k+4) false) .undefined,some r,getActiveScriptOrModule h.contexts⟩] ∧
      Code r last ⟨k+4⟩ (.promiseClosure (.resume h.nextSuspension false)) := by
  let m := States.finish r h k j
  let value := delivered r m ⟨k+1⟩ ⟨j+1⟩ false .undefined
  obtain ⟨made,ext,live,pair,valid,space,_,jobs⟩ := factory (caller := caller) (opts := opts)
    promise clear free
  have sent := send (caller := caller) (opts := opts) (v := .undefined) pair.resolve live valid
    (by intro _ _ bad; cases bad)
  have created : Runs (ecmaDispatch caller opts) h
      (promiseResolve r r.promiseConstructor .undefined) value (.ok ⟨k+1⟩) := by
    apply Runs.bind_normal made
    exact Runs.bind_normal sent .done
  obtain ⟨target,_,kept,records,_,_⟩ := delivered_at r m ⟨k+1⟩ ⟨j+1⟩ false .undefined
  have available : Clear ⟨value,k+4⟩ := by
    intro x high
    have ne : x ≠ ⟨k+1⟩ := by
      rintro rfl
      change k+4 ≤ k+1 at high
      omega
    exact (kept x ne).trans (space x high)
  obtain ⟨last,ran,reg⟩ := enqueue created target available
  refine ⟨last,ran,⟨?_,?_⟩,reg.contexts,reg.suspended,reg.next,reg.generators,reg.job,reg.code false⟩
  · intro x cell found
    have ne : x ≠ ⟨k+1⟩ := by
      rintro rfl
      have none := clear ⟨k+1⟩ (by simp)
      rw [found] at none
      contradiction
    exact reg.objects x cell ne ((kept x ne).trans (ext.1 x cell found))
  · intro x recId found
    have ne : x ≠ ⟨j+1⟩ := by
      rintro rfl
      have none := free ⟨j+1⟩ (by simp)
      rw [found] at none
      contradiction
    rw [reg.records]
    exact (records x ne).trans (ext.2 x recId found)

end Ecma262.Runtime.DisposalAudit
