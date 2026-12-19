module

public import Ecma262.Runtime.ArrayPublic.Receiver
public import Ecma262.Runtime.RegExpReplaceAudit.Captures

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayFolds
open ReferenceRecords ArrayFn

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- The list in FindViaPredicate. For reductions this same list models
the mathematical cursor before each increment or decrement. -/
def indices (descending : Bool) (length : Nat) : List Nat :=
  if descending then (List.range length).reverse else List.range length

theorem count (d : Bool) (n : Nat) : (indices d n).length = n := by
  cases d <;> simp [indices]

theorem visited (d : Bool) (n i : Nat) : i ∈ indices d n ↔ i < n := by
  cases d <;> simp [indices]

theorem once (d : Bool) (n : Nat) : (indices d n).Nodup := by
  cases d
  · exact List.nodup_range
  · exact List.pairwise_reverse.mpr (List.nodup_range.imp (fun ne => Ne.symm ne))

theorem position (d : Bool) (n j : Nat) (ok : j < (indices d n).length) :
    (indices d n)[j] = if d then n - j - 1 else j := by
  cases d
  · exact List.getElem_range ok
  · simp only [indices,ite_true,List.getElem_reverse,List.getElem_range,List.length_range]
    omega

private theorem mapped (d : Bool) (n : Nat) :
    indices d n = (List.range n).map (fun j => if d then n - j - 1 else j) := by
  apply List.ext_getElem (by simp [count])
  intro j left right
  rw [position,List.getElem_map,List.getElem_range]

private theorem map_loop (xs : List Nat) (g : Nat → Nat)
    (f : Nat → α → Program (ForInStep α)) (a : α) :
    forIn (xs.map g) a f = forIn xs a (fun j => f (g j)) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.forIn_cons,Bind.bind]
    congr 1
    funext y
    cases y
    · rfl
    · exact ih _

theorem iterations (d : Bool) (n : Nat) (a : α)
    (f : Nat → α → Program (ForInStep α)) :
    forIn [:n] a (fun j => f (if d then n - j - 1 else j)) =
      forIn (indices d n) a f := by
  rw [mapped,map_loop,Std.Legacy.Range.forIn_eq_forIn_range',List.range_eq_range']
  simp [Std.Legacy.Range.size]

def check (callback : Value) : Effect Unit :=
  followed (slot Cell.callable callback) fun ok =>
  if ok then success () else failure .typeError

theorem checked (δ : Dispatch) (callback : Value) :
    run δ (checkCallback callback) = check callback := by
  simp only [checkCallback,check,Bind.bind,run_bind,run_callable]
  apply congrArg (followed _)
  funext b
  cases b
  · exact run_raise _
  · exact run_done _

theorem checked_ok :
    check callback h f (.ok ()) ↔ f = h ∧
      ∃ o c, callback = .object o ∧ h.objects o = some c ∧ c.callable = true := by
  cases callback <;> simp [check,slot,followed,objectSlot,success,ReferenceRecords.failure] <;> grind

theorem checked_error :
    check callback h f (.error err) ↔ f = h ∧ err = .fault .typeError ∧
      ∀ o, callback = .object o → ∃ c, h.objects o = some c ∧ c.callable = false := by
  cases callback <;> simp [check,slot,followed,objectSlot,success,ReferenceRecords.failure] <;> grind

/-- With the safe-integer bound from LengthOfArrayLike the formatting
command is exactly the decimal spelling and cannot modify the heap. -/
theorem key_effect {i : Nat} (safe : i < 2^53) (r : Realm) :
    run δ (indexKey i) = RegExpReplaceAudit.decimalKey i :=
  RegExpReplaceAudit.run_decimal safe r.options.roundUp

end Ecma262.Runtime.ArrayFolds
