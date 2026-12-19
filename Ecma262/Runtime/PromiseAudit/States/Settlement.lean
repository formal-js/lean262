module

public import Ecma262.Runtime.PromiseAudit.States.Override

@[expose] public section

namespace Ecma262.Runtime.PromiseAudit.States
open HostLayer RealmStages

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {h f : Heap} {r caller : Realm} {o other yes no : ObjectId} {id : RecordId}
    {opts : ScriptSyntax.Options} {i k j : Nat}

def terminal (reject : Bool) :=
  if reject then PromiseState.rejected .undefined else .fulfilled .undefined

def ended (r : Realm) (h : Heap) (o : ObjectId) (id : RecordId) (reject : Bool) :=
  let changed := (store h id (.once none)).set o (plain r (terminal reject))
  if reject then Rejections.event changed o .reject else changed

theorem away {fn : ObjectId} {op : Builtin} {s : PromiseState}
    (code : Code r h fn op) (cell : h.objects o = some (plain r s)) : fn ≠ o := by
  intro eq
  subst fn
  obtain ⟨_,found,flavor,_⟩ := code.live
  cases found.symm.trans cell
  contradiction

theorem preserve {fn : ObjectId} {op : Builtin}
    (code : Code r h fn op) (read : f.objects fn = h.objects fn) : Code r f fn op := by
  obtain ⟨_,live,flavor,owner,callable⟩ := code.live
  exact ⟨_,read.trans live,flavor,owner,callable⟩

/-- Both settled phases are reached using the original resolving functions.
Here the payload is undefined so even the empty-result distinction matters. -/
theorem settle (live : Installed r h i) (cell : h.objects o = some (initial r.promiseProto))
    (pair : Pair r h id yes no) (valid : Available h id o) (reject : Bool)
    (clear : Clear ⟨h,k⟩) (free : vacant h j) :
    let f := ended r h o id reject
    Runs (ecmaDispatch caller opts) h
      (call (.object (if reject then no else yes)) .undefined [.undefined]) f (.ok .undefined) ∧
    Installed r f i ∧ f.objects o = some (plain r (terminal reject)) ∧
    Pair r f id yes no ∧ Status (ecmaDispatch caller opts) r f id o yes (terminal reject) ∧
    Resolved f id (terminal reject) ∧ Settled (terminal reject) ∧
    (∀ x, x ≠ o → f.objects x = h.objects x) ∧ Clear ⟨f,k⟩ ∧ vacant f j := by
  intro f
  have read (x : ObjectId) (ne : x ≠ o) : f.objects x = h.objects x := by
    cases reject <;> exact Heap.get_other _ _ _ _ ne
  have stable : Pair r f id yes no :=
    ⟨preserve pair.resolve (read _ (away (s := .pending [] []) pair.resolve cell)),
     preserve pair.reject (read _ (away (s := .pending [] []) pair.reject cell))⟩
  have spent : Spent f id := by cases reject <;> exact stored _ _ _
  have done : Settled (terminal reject) := by cases reject <;> simp [Settled,terminal,Pending]
  refine ⟨?_,?_,?_,stable,.settled done spent,.inl done,done,read,?_,?_⟩
  · cases reject
    · let pre := store (entered r yes h) id (.once none)
      have source : pre.objects o = some (initial r.promiseProto) := cell
      have change : Runs (ecmaDispatch caller opts) pre (fulfillPromise r o .undefined)
          (pre.set o (plain r (.fulfilled .undefined))) (.ok ()) :=
        (Rejections.fulfill_iff source (fs := []) (rs := []) (flag := false) rfl).mpr .done
      exact attempt pair.resolve valid .undefined .undefined [] change
    · let pre := store (entered r no h) id (.once none)
      have source : pre.objects o = some (initial r.promiseProto) := cell
      have change : Runs (ecmaDispatch caller opts) pre (rejectPromise r o .undefined)
          (Rejections.event (pre.set o (plain r (.rejected .undefined))) o .reject) (.ok ()) :=
        (Rejections.reject_iff source (fs := []) (rs := []) (flag := false) rfl).mpr .done
      exact attempt pair.reject valid .undefined .undefined [] change
  · have a := keep_install (s := .pending [] []) live cell (plain r (terminal reject))
    cases reject <;> exact ⟨a.ctor,a.proto,a.methods⟩
  · cases reject <;> exact Heap.get_set _ _ _
  · intro x high
    have ne : x ≠ o := fun eq => by subst x; cases cell.symm.trans (clear _ high)
    exact (read _ ne).trans (clear _ high)
  · intro x high
    have ne : x ≠ id := fun eq => by subst x; cases valid.symm.trans (free _ high)
    have old : (store h id (.once none)).promiseRecords x = none := by
      simp only [store,ite_eq_right ne,free _ high]
    cases reject <;> exact old

end Ecma262.Runtime.PromiseAudit.States
