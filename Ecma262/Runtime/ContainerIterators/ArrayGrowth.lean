module

public import Ecma262.Runtime.ContainerIterators.Array

@[expose] public section

namespace Ecma262.Runtime.ContainerIterators.Array
open ArrayInstances Invariants
open DestructuringAudit.Fresh (Ready install data newLength index_run)
open StandardConstructors.Generic (pushed)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 2200

variable {h : Heap} {o g fn id : ObjectId} {c source : Cell} {n : Nat} {w : Bool}
    {r caller : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

/-- Reading the live length of an actual Array, including the coercion of
its length value back to the mathematical integer. -/
theorem measured (r : Realm) (present : h.objects o = some source)
    (valid : arrayObject source) (shape : Shape source.base n w) :
    Runs (ecmaDispatch caller opts host policy) h (measure r o source) h (.ok n) := by
  have length : Runs (ecmaDispatch caller opts host policy) h (get o lengthKey) h
      (.ok (.number (Number.ofInt n))) :=
    (read_length present (ecma_array _ _ _ _ _ _ valid) shape).mpr ⟨rfl,rfl⟩
  unfold measure
  rw [valid.2.1]
  change Runs _ _ (lengthOfArrayLike _ _) _ _
  apply Runs.bind_normal length
  obtain ⟨_,m,num,val⟩ := integral shape
  have bits : (Number.ofInt n).intForBits = (n : Int) := by
    rw [num,Number.intForBits,val,Nat.mul_div_cancel _ (by decide : 0 < Number.scale)]
    rfl
  have int : toIntegerOrInfinity r.options (.number (Number.ofInt n)) = .done (.finite n) := by
    rw [num] at bits ⊢
    exact congrArg (fun i => Eval.done (Extended.finite i)) bits
  have bound := shape.bound
  have exactLen : toLength r.options (.number (Number.ofInt n)) = .done (Number.ofInt n) := by
    rw [toLength,int]
    change Eval.done (Number.ofInt ↑(min (2^53-1) (Int.ofNat n).toNat)) = _
    rw [Nat.min_eq_right (show (Int.ofNat n).toNat ≤ 2^53-1 from (by omega : n ≤ 2^53-1))]
    rfl
  rw [exactLen]
  change Runs _ _ (.done (Number.ofInt n).intForBits.toNat) _ _
  rw [bits];exact .done

theorem valueAt {s : JSString} {v : Value} (r : Realm)
    (present : h.objects o = some source) (valid : arrayObject source)
    (render : Number.ToString (Number.ofInt n) decimal s) (own : source.base.own (.str s) = some (data v)) :
    Runs (ecmaDispatch caller opts host policy) h (project r o n .value) h (.ok v) := by
  let d := ecmaDispatch caller opts host policy
  have key : Runs d h (indexKey n) h (.ok (.str s)) :=
    (index_run _ _ _ _).mpr ⟨rfl,_,render,rfl⟩
  have methods : UsesArray d h o source ((h.contexts.head?.map ExecutionContext.realm).getD caller) :=
    ecma_array caller opts host policy h o valid
  apply Runs.bind_normal key
  apply (method_iff (p := ordinaryGet o (.str s) (.object o)) present methods rfl).mpr
  have read : Runs d h (invoke o (.own (.str s))) h (.ok (source.base.own (.str s))) :=
    (method_iff (p := .done (source.base.own (.str s))) present methods rfl).mpr .done
  apply Runs.bind_normal read
  rw [own]; exact .done

/-- At the old length, appending before the next call exposes the new
element. The array's own exotic DefineOwnProperty, index rendering and
the next method's Get all execute under the same dispatch. -/
theorem append_before_next (method : Installed h fn r .arrayNext)
    (present : h.objects o = some source) (ready : Ready source n)
    (small : n < 2^32-1) (found : h.objects g = some c)
    (slot : c.arrayIterator = some ⟨some o,n,.value⟩) (sep : o ≠ g)
    (free : h.objects id = none) (v : Value) :
    let d := ecmaDispatch caller opts host policy
    ∃ key mid last, Runs d h (indexKey n) h (.ok key) ∧
      Runs d h (createDataPropertyOrThrow o key v) mid (.ok ()) ∧
      Runs d mid (call (.object fn) (.object g) []) last (.ok (.object id)) ∧
      last.objects id = some (Enumeration.hasDone r v false) ∧
      last.objects g = some {c with arrayIterator := some ⟨some o,n+1,.value⟩} := by
  intro d
  obtain ⟨s,render⟩ := Number.ToString.total (Number.ofInt n) decimal
  let updated := install source n n (.str s) v
  let mid := h.set o updated
  let start := pushed r mid fn
  let reading := advance start g c ⟨some o,n,.value⟩ n
  have change := ready.install render v
  have good : Ready updated (n+1) := by
    simpa only [newLength,ite_eq_left small,Nat.max_eq_right (Nat.le_succ n),updated] using change.ready
  have receiver : start.objects o = some updated := h.get_set _ _
  have iterator : mid.objects g = some c := (h.get_other _ _ _ sep.symm).trans found
  have still : Installed mid fn r .arrayNext := by
    have apart : fn ≠ o := by
      obtain ⟨fnCell,live,_,_,callable⟩ := method.live
      rintro rfl;rw [present] at live;cases live
      rw [ready.valid.2.2.1] at callable;contradiction
    obtain ⟨fnCell,live,rest⟩ := method.live
    exact ⟨fnCell,(h.get_other _ _ _ apart).trans live,rest⟩
  have before : reading.objects o = some updated := (start.get_other _ _ _ sep).trans receiver
  have available : reading.objects id = none :=
    (start.get_other _ _ _ (decidedFresh free found).symm).trans
      ((h.get_other _ _ _ (decidedFresh free present).symm).trans free)
  have got : Runs d reading (project r o n .value) reading (.ok v) :=
    valueAt r before good.valid render change.written
  have length : Runs d start (measure r o updated) start (.ok (n+1)) :=
    measured r receiver good.valid good.shape
  exact ⟨.str s,mid,_,(index_run _ _ _ _).mpr ⟨rfl,s,render,rfl⟩,
    (ready.definition (TemplateAudit.ecma _ _ _ _) present render v).run,
    yield still iterator slot receiver length (Nat.lt_succ_self n) iterator slot got available [],
    Heap.get_set _ _ _,published available (start.get_set _ _) r v false⟩

end Ecma262.Runtime.ContainerIterators.Array
