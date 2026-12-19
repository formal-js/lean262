module

public import Ecma262.CollectionCost.GroupingCostInput

@[expose] public section

namespace Ecma262.CollectionCost.GroupingCost
open Collections Grouping Ecma262.Runtime
open CollectionKeys (normal)

/-- Every paid input update follows a normal iterator step and a normal
callback. The next step starts in exactly the resulting heap. -/
inductive Prefix (δ : Dispatch) (r : Realm) (it : IteratorRecord) (cb : Value) :
    Heap → Nat → Tree → Heap → Rows → Nat → Tree → Prop where
  | nil : Prefix δ r it cb h i s h [] 0 s
  | more {s : Tree} {i : Nat} (room : i < 2^53-1)
      (take : Runs δ h (it.takeValue r) m (.ok (some v)))
      (key : Runs δ m (it.onAbrupt r (call cb .undefined [v,.number (.ofInt i)])) z (.ok k))
      (tail : Prefix δ r it cb z (i+1) (inputStep s k v).2 f rows n t) :
      Prefix δ r it cb h i s f ((k,v)::rows) ((inputStep s k v).1+n) t

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {cb items : Value}
    {h m f : Heap} {s t : Tree} {i n : Nat} {rows : Rows} {err : Abrupt}

theorem Prefix.measured (p : Prefix δ r it cb h i s m rows n t) :
    loop s rows = (n,t) := by
  induction p with
  | nil => rfl
  | more _ _ _ _ ih => simp only [loop,ih]

/-- A successful trace follows the same concrete tree transitions. The
final done observation is explicit and contributes no descent. -/
theorem paid (trace : Trace δ r it cb h i f rows) (tree : Tree) :
    ∃ last, Prefix δ r it cb h i tree last rows (loop tree rows).1 (loop tree rows).2 ∧
      Runs δ last (it.takeValue r) f (.ok none) := by
  induction trace generalizing tree with
  | done _ last => exact ⟨_,.nil,last⟩
  | @next x mid v after k final rest i room take key later ih =>
    obtain ⟨last,prf,done⟩ := ih (inputStep tree k v).2
    exact ⟨last,.more room take (IteratorAbrupt.on_abrupt.mpr ⟨_,.ok k,key,rfl,rfl⟩) prf,done⟩

theorem Prefix.limit (p : Prefix δ r it cb h i s m rows n t)
    (allowed : i ≤ 2^53-1) : i + rows.length ≤ 2^53-1 := by
  induction p with
  | nil => exact allowed
  | more room _ _ _ ih => rw [List.length_cons]; have := ih (by omega); omega

/-- Failure of the guard, next or protected callback. None executes an
index operation. IteratorClose and its effects remain in the final step. -/
def Failed (δ : Dispatch) (r : Realm) (it : IteratorRecord) (cb : Value)
    (h : Heap) (i : Nat) (f : Heap) (err : Abrupt) : Prop :=
  if i ≥ 2^53-1 then
    IteratorAbrupt.Fresh δ r it .typeError h f (.error err : Outcome (Grouping.State ⊕ Output))
  else Runs δ h (it.takeValue r) f (.error err) ∨
    ∃ mid v, Runs δ h (it.takeValue r) mid (.ok (some v)) ∧
      Runs δ mid (it.onAbrupt r (call cb .undefined [v,.number (.ofInt i)])) f (.error err)

theorem failed {b : Buckets} (bad : Runs δ h (Grouping.step r it cb (i,b)) f (.error err)) :
    Failed δ r it cb h i f err := by
  rw [Grouping.step] at bad
  unfold Failed
  by_cases high : i ≥ 2^53-1
  · rw [ite_eq_left high] at bad ⊢
    exact (SumProof.close_error_iff _ _ _ _).mp bad
  rw [ite_eq_right high] at bad ⊢
  rcases Conventions.question_iff.mp bad with ⟨mid,item,take,later⟩|⟨_,take,eq⟩
  · cases item with
    | none => cases later
    | some v =>
      rcases Conventions.question_iff.mp later with ⟨_,_,_,never⟩|⟨_,reply,eq⟩
      · cases never
      · cases eq; exact .inr ⟨mid,v,take,reply⟩
  · cases eq; exact .inl take

theorem interrupted
    (run : Runs δ h (Program.repeatFrom (i,Storage.store s) (Grouping.step r it cb)) f (.error err)) :
    ∃ mid rows n t, Prefix δ r it cb h i s mid rows n t ∧
      Failed δ r it cb mid (i + rows.length) f err := by
  let P := fun (x : Heap) (q : Grouping.State) (y : Heap) (out : Outcome Output) =>
    out = .error err → ∀ tree, q.2 = Storage.store tree →
      ∃ mid rows n t, Prefix δ r it cb x q.1 tree mid rows n t ∧
        Failed δ r it cb mid (q.1 + rows.length) y err
  suffices P h (i,Storage.store s) f (.error err) from this rfl s rfl
  refine EnvironmentRecords.iterate P ?_ ?_ ?_ (Conventions.repeat_iff.mp run)
  · intro _ _ _ _ _ eq; contradiction
  · rintro x y ⟨j,b⟩ e last eq tree _
    cases eq
    exact ⟨x,[],0,tree,.nil,failed last⟩
  · rintro x y z ⟨j,b⟩ next out one later eq tree stored
    change b = Storage.store tree at stored
    subst b
    rw [Grouping.step] at one
    by_cases high : j ≥ (2^53-1 : Nat)
    · rw [ite_eq_left high] at one
      exact False.elim (CollectionKeys.Grouping.close_failure one)
    rw [ite_eq_right high] at one
    obtain ⟨mid,item,take,done⟩ := normal one
    cases item with
    | none => cases done
    | some v =>
      obtain ⟨_,k,key,returned⟩ := normal done
      cases returned
      obtain ⟨last,rows,n,t,prf,stop⟩ := later eq (inputStep tree k v).2 (erase_step tree k v).symm
      refine ⟨last,(k,v)::rows,_,t,.more (by omega) take key prf,?_⟩
      simp only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] at stop ⊢
      exact stop

theorem start_collect (r : Realm) (items cb : Value) :
    collect r items cb =
      Program.bind (acquire r items cb) fun it =>
        Program.repeatFrom (0,Storage.store (start (List Value))) (Grouping.step r it cb) := by
  have init : Storage.store (start (List Value)) = Grouping.empty := Storage.ext (start_view _)
  simp only [collect,acquire,Bind.bind,Program.bind_assoc,init]
  apply congrArg (Program.bind _)
  funext u
  apply congrArg (Program.bind _)
  funext allowed
  cases allowed <;> rfl

theorem interrupted_cost (bad : Runs δ h (collect r items cb) f (.error err)) :
    Runs δ h (acquire r items cb) f (.error err) ∨
    ∃ first it mid rows, Runs δ h (acquire r items cb) first (.ok it) ∧
      Prefix δ r it cb first 0 (start (List Value)) mid rows (gather rows).1 (gather rows).2 ∧
      Failed δ r it cb mid rows.length f err ∧ rows.length ≤ 2^53-1 ∧
      (gather rows).1 ≤ rows.length * (3 * Index.ceiling (order rows).length) := by
  rw [start_collect] at bad
  rcases Conventions.question_iff.mp bad with ⟨first,it,got,work⟩|⟨_,abort,eq⟩
  · obtain ⟨mid,rows,n,t,prf,stop⟩ := interrupted work
    have measured : gather rows = (n,t) := prf.measured
    refine .inr ⟨first,it,mid,rows,got,by rw [measured]; exact prf,by simpa using stop,
      by simpa using prf.limit (by decide),(gather_cost rows).2⟩
  · cases eq; exact .inl abort

end Ecma262.CollectionCost.GroupingCost
