module

public import Ecma262.Runtime.StandardConstructors.Generic
public import Ecma262.Runtime.StandardConstructors.Entries

@[expose] public section

namespace Ecma262.Runtime.StandardConstructors.Generic
open StandardObjects ArrayFn
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

variable {r caller : Realm} {h final : Heap} {o fresh cb methodId : ObjectId} {fn c : Cell}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}
  {n : Nat} {w : Bool}

open ArrayInstances

def sized (n : Nat) (w : Bool) : Cell :=
  {base := (Ordinary.create none).put lengthKey (lengthProp n w)}

theorem size (n : Nat) (w : Bool) :
    (sized n w).flavor = .ordinary ∧ (sized n w).base.prototype = none ∧
    (sized n w).base.own lengthKey = some (lengthProp n w) ∧
    ∀ k, k ≠ lengthKey → (sized n w).base.own k = none := by
  refine ⟨rfl,rfl,by simp [sized,Ordinary.put],?_⟩
  intro k diff
  simp [sized,Ordinary.put,Ordinary.create,diff]

theorem readOwn {k : Key} (found : h.objects o = some c) (kind : c.flavor = .ordinary) (plain : c.typedArray = none)
    (own : c.base.own k = some ⟨.data v w,e,config⟩) :
    Runs (ecmaDispatch caller opts host policy) h (get o k) h (.ok v) := by
  refine .step (.invoke found (body := ordinaryGet o k (.object o)) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody]
  refine .step (.invoke found (body := .done (c.base.own k)) ?_ .done) ?_
  · simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody]
  rw [own];exact .done

theorem asReceiver (found : h.objects o = some c) (kind : c.flavor = .ordinary) (plain : c.typedArray = none)
    (own : c.base.own lengthKey = some (lengthProp n w)) (small : n < 2^32) (r : Realm) :
    Runs (ecmaDispatch caller opts host policy) h (receiver r (.object o)) h (.ok (o,n)) := by
  have getLen : Runs (ecmaDispatch caller opts host policy) h (get o lengthKey) h
      (.ok (.number (Number.ofInt n))) := readOwn found kind plain own
  have len : Runs (ecmaDispatch caller opts host policy) h (lengthOfArrayLike r o) h (.ok n) := by
    apply Runs.bind_normal getLen
    obtain ⟨m,eq⟩ := Index.representable n (by omega)
    have bits : (Number.ofInt n).intForBits = (n:Int) := by
      rw [Index.exact_integer eq,Number.intForBits,eq,Nat.mul_div_cancel _ (by decide : 0 < Number.scale)]
      rfl
    have coerce : toIntegerOrInfinity r.options (.number (Number.ofInt n)) = .done (.finite n) := by
      rw [Index.exact_integer eq] at bits ⊢
      exact congrArg (fun z => Eval.done (Extended.finite z)) bits
    have clipped : toLength r.options (.number (Number.ofInt n)) = .done (Number.ofInt n) := by
      rw [toLength,coerce]
      change Eval.done (Number.ofInt ↑(min (2^53-1) (Int.ofNat n).toNat)) = _
      rw [Nat.min_eq_right (show (Int.ofNat n).toNat ≤ 2^53-1 from (by omega : n ≤ 2^53-1))]
      rfl
    rw [clipped]
    change Runs _ _ (.done (Number.ofInt n).intForBits.toNat) _ _
    rw [bits]
    exact .done
  exact Runs.bind_normal (k := fun n => .done (o,n)) len .done

def lengthCell (c : Cell) (n : Nat) := {c with base := c.base.put lengthKey (lengthProp n true)}

/-- The write is an ordinary Set, so it needs no exotic length logic.
The non-configurable data property may be updated when writable. -/
theorem storeLength (found : h.objects o = some c) (kind : c.flavor = .ordinary) (plain : c.typedArray = none)
    (own : c.base.own lengthKey = some (lengthProp n true)) (len : Nat) :
    Runs (ecmaDispatch caller opts host policy) h (setLength o len)
      (h.set o (lengthCell c len)) (.ok ()) := by
  let val := number len
  have query : Runs (ecmaDispatch caller opts host policy) h
      (invoke o (.own lengthKey)) h (.ok (some (lengthProp n true))) := by
    refine .step (.invoke found (body := .done (c.base.own lengthKey)) ?_ .done) ?_
    · simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody]
    rw [own];exact .done
  have put : Runs (ecmaDispatch caller opts host policy) h
      (invoke o (.defineOwn lengthKey (lengthChange {} len none)))
      (h.set o (lengthCell c len)) (.ok true) := by
    apply (StringInstances.invoke_iff found (p := saveChange o c (c.base.defineOwnProperty lengthKey
      (lengthChange {} len none))) ?_).mpr
    · rw [define_length own _ _ _ ⟨rfl,rfl⟩]
      exact .step (.write found) .done
    · simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody]
  refine .step (response := .ok true) (.invoke found (body := ordinarySet o lengthKey val (.object o)) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody,val]
  apply Runs.bind_normal query
  apply Runs.bind_normal query
  exact put

theorem frozenLength (found : h.objects o = some c) (kind : c.flavor = .ordinary) (plain : c.typedArray = none)
    (own : c.base.own lengthKey = some (lengthProp n false)) (len : Nat) :
    Runs (ecmaDispatch caller opts host policy) h (setLength o len) h (.error (.fault .typeError)) := by
  refine .step (response := .ok false) (.invoke found
    (body := ordinarySet o lengthKey (number len) (.object o)) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody]
  refine .step (.invoke found (body := .done (c.base.own lengthKey)) ?_ .done) ?_
  · simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody]
  rw [own];exact .done

end Ecma262.Runtime.StandardConstructors.Generic
