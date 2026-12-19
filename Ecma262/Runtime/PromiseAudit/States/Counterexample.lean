module

public import Ecma262.Runtime.PromiseAudit.States.Settlement

@[expose] public section

namespace Ecma262.Runtime.PromiseAudit.States
open RealmStages

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {h f : Heap} {r caller : Realm} {o other yes no : ObjectId} {id : RecordId}
    {opts : ScriptSyntax.Options} {i k j : Nat} {reject : Bool}

/-- p.then = Promise.prototype.then.bind(q) via an own data property.
The queued job would call one of p's two resolving functions with the
result of q. At the end of the call p is still pending in both cases. -/
structure Redirected (δ : Dispatch) (r : Realm) (h : Heap) (i : Nat) (o other yes no : ObjectId)
    (reject : Bool) : Prop where
  trace : ∃ bound intermediate before after result cap,
    Runs δ h (functionBind (.object ⟨i+11⟩) (.object other) []) intermediate (.ok (.object bound)) ∧
    Runs δ intermediate (createDataPropertyOrThrow o (key "then") (.object bound)) before (.ok ()) ∧
    hasState before o (.pending [] []) ∧ hasState before other (terminal reject) ∧
    yes ≠ no ∧ Has before Cell.callable yes ∧ Has before Cell.callable no ∧
    Runs δ before (invokeValue r (.object o) (key "then") [.object yes,.object no])
      after (.ok (.object result)) ∧
    hasState after o (.pending [] []) ∧
    added before after = [.reaction ⟨some cap,reject,some ⟨if reject then no else yes,none⟩⟩ .undefined] ∧
    after.promiseJobs.length = before.promiseJobs.length + 1

theorem redirect_case (live : Installed r h i)
    (source : h.objects o = some (initial r.promiseProto))
    (target : h.objects other = some (plain r (terminal reject))) (different : other ≠ o)
    (pair : Pair r h id yes no) (clear : Clear ⟨h,k⟩) (free : vacant h j) :
    Redirected (ecmaDispatch caller opts) r h i o other yes no reject := by
  let δ := ecmaDispatch caller opts
  let b : ObjectId := ⟨k⟩
  let mid := boundHeap r h i other b
  let before := mid.set o (custom r b)
  let after := afterThen r before i (k+1) j (terminal reject) other yes no
  obtain ⟨built,keep,named,old⟩ :=
    bind (caller := caller) (opts := opts) live (bound := b) (clear _ (Nat.le_refl _)) other
  have first : mid.objects o = some (plain r (.pending [] [])) := keep.1 _ _ source
  have also : before.objects other = some (plain r (terminal reject)) :=
    (Heap.get_other _ _ _ _ different).trans (keep.1 _ _ target)
  have now : before.objects o = some (custom r b) := Heap.get_set _ _ _
  have installed : Installed r before i := keep_install (keep.installed live) first _
  have bc : before.objects b = some (States.named r i other) := by
    have ne : b ≠ o := fun eq => by subst o; cases source.symm.trans (clear b (Nat.le_refl _))
    exact (Heap.get_other _ _ _ _ ne).trans named
  have preserveCode (x : ObjectId) (op : Builtin) (code : Code r h x op) : Code r before x op :=
    preserve (keep.thenCode code) (Heap.get_other _ _ _ _ (away (keep.thenCode code) first))
  have clear' : Clear ⟨before,k+1⟩ := by
    intro x high
    have ne : x ≠ b := fun eq => by subst x; exact Nat.not_succ_le_self _ high
    have absent := clear x (Nat.le_of_succ_le high)
    have diff : x ≠ o := fun eq => by subst x; cases source.symm.trans absent
    exact (Heap.get_other _ _ _ _ diff).trans ((old x ne).trans absent)
  have available : vacant before j := free
  obtain ⟨called,_,obs,stable,_⟩ := standard_then (caller := caller) (opts := opts)
    installed also (preserveCode _ _ pair.resolve) (preserveCode _ _ pair.reject) clear' available
  obtain ⟨cy,presentY,flavorY,_,callY⟩ := (preserveCode _ _ pair.resolve).live
  obtain ⟨cn,presentN,flavorN,_,callN⟩ := (preserveCode _ _ pair.reject).live
  have ne : yes ≠ no := by
    intro eq
    rw [eq,presentN] at presentY
    cases presentY
    cases flavorY.symm.trans flavorN
  refine ⟨b,mid,before,after,(capAt (k+1)).promise,capAt (k+1),built,shadow first b,
    ⟨_,false,now,rfl⟩,⟨_,false,also,rfl⟩,ne,⟨_,presentY,callY⟩,⟨_,presentN,callN⟩,redirect now bc called,
    ⟨_,false,stable _ _ different.symm now,rfl⟩,?_,?_⟩
  · cases reject
    · exact (obs.fulfilled _).mp rfl
    · exact (obs.rejected _).mp rfl
  · exact obs.settled.mp (by cases reject <;> simp [Settled,Pending,terminal])

/-- An interpretation of either introductory implication as a universal
test on ordinary method calls contradicts the operational semantics. -/
def Unqualified (δ : Dispatch) (r : Realm) (reject : Bool) : Prop :=
  ∀ h f o state yes no result cap,
    hasState h o state → yes ≠ no → Has h Cell.callable yes → Has h Cell.callable no →
    Runs δ h (invokeValue r (.object o) (key "then") [.object yes,.object no]) f
      (.ok (.object result)) →
    added h f = [.reaction ⟨some cap,reject,some ⟨if reject then no else yes,none⟩⟩ .undefined] →
    if reject then Rejected state else Fulfilled state

theorem Redirected.refutes {δ : Dispatch} (case₀ : Redirected δ r h i o other yes no reject) :
    ¬ Unqualified δ r reject := by
  intro universal
  obtain ⟨_,_,_,_,_,_,_,_,pending,_,ne,first,second,ran,_,jobs,_⟩ := case₀.trace
  have impossible := universal _ _ _ _ _ _ _ _ pending ne first second ran jobs
  cases reject <;> simp [Rejected,Fulfilled] at impossible

end Ecma262.Runtime.PromiseAudit.States
