module

public import Ecma262.Runtime.TypedJoin.Access

@[expose] public section

namespace Ecma262.Runtime.TypedJoin
open StandardObjects ReferenceRecords WeakConstructors TypedConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r base : Realm} {h mid z : Heap} {o fn : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv sep : Value} {args : List Value} {k : Key} {label name : JSString}
  {op : TypedMethod} {sem : Effect Value} {c backing : Cell}
  {v : TypedArraySlots} {w : TypedWitness} {b : BufferSlots} {n i : Nat}
local notation "dispatch" => ecmaDispatch base opts host policy

/-- The two length slots are set together. This invariant holds for
fixed allocations and each successful aligned ArrayBuffer layout. -/
def Coherent (v : TypedArraySlots) : Prop :=
  v.byteLength = v.arrayLength.map (· * v.element.size)

theorem fixed (buf : ObjectId) (e : Buffer.Element) (off n : Nat) :
    Coherent (fixedTypedArray buf e off n) := rfl

theorem layout {e : Buffer.Element} {fixed : Bool} {capacity offset : Nat} {request : Option Nat}
    (aligned : offset % e.size = 0)
    (ok : typedArrayLayout o e fixed capacity offset request = .ok v) : Coherent v := by
  rw [layout_iff aligned] at ok
  cases request with
  | some n => obtain ⟨_,rfl⟩ := ok; rfl
  | none =>
    cases fixed <;> simp only [Layout,Bool.false_eq_true,ite_false,ite_true] at ok
    · obtain ⟨_,rfl⟩ := ok; rfl
    · obtain ⟨_,_,rfl⟩ := ok; rfl

def Fits (w : TypedWitness) : Prop :=
  ∃ cap, w.cached = some cap ∧ w.view.byteOffset ≤ cap ∧
    ∀ n, w.view.arrayLength = some n → w.view.byteOffset + n * w.view.element.size ≤ cap

theorem fits : w.outOfBounds = false ↔ Fits w := by
  cases cache : w.cached with
  | none => simp [Fits,cache,TypedWitness.outOfBounds]
  | some cap =>
    cases len : w.view.arrayLength <;>
      simp [Fits,cache,len,TypedWitness.outOfBounds]

theorem width (view : Buffer.Element) : 0 < view.size := Buffer.Element.size_pos view

theorem bytes (ok : Coherent w.view) : w.byteLength = w.length * w.view.element.size := by
  unfold Coherent at ok
  cases len : w.view.arrayLength <;> simp [TypedWitness.byteLength,TypedWitness.length,ok,len]

theorem extent (valid : Fits w) (capacity : w.cached = some n) :
    w.view.byteOffset + w.length * w.view.element.size ≤ n := by
  obtain ⟨_,eq,start,full⟩ := valid
  cases eq.symm.trans capacity
  cases len : w.view.arrayLength with
  | some k => simpa [TypedWitness.length,len] using full _ len
  | none =>
    simp only [TypedWitness.length,len,capacity,Option.getD_some]
    have := Nat.div_mul_le_self (n - w.view.byteOffset) w.view.element.size
    omega

theorem length_bound (valid : Fits w) (capacity : w.cached = some n) (small : n < 2^53) :
    w.length < 2^53 := by
  have le := extent valid capacity
  have nonzero := Nat.mul_le_mul_left w.length (width w.view.element)
  rw [Nat.mul_one] at nonzero
  omega

/-- A resized tracking view ignores the trailing incomplete element.
Even when no complete elements fit, offset = capacity is valid. -/
theorem tracking (auto : v.arrayLength = none) (consistent : Coherent v)
    (inside : v.byteOffset ≤ n) :
    let w : TypedWitness := ⟨o,v,some n⟩
    w.outOfBounds = false ∧ w.length = (n-v.byteOffset) / v.element.size ∧
    w.byteLength + (n-v.byteOffset) % v.element.size = n-v.byteOffset ∧
    v.byteOffset + w.byteLength ≤ n ∧ n < v.byteOffset + w.byteLength + v.element.size := by
  let w : TypedWitness := ⟨o,v,some n⟩
  have len : w.length = (n-v.byteOffset) / v.element.size := by simp [w,TypedWitness.length,auto]
  have count := bytes (w := w) consistent
  rw [len,Nat.mul_comm] at count
  have total : w.byteLength + (n-v.byteOffset) % v.element.size = n-v.byteOffset := by
    rw [count,Nat.div_add_mod]
  have rem := Nat.mod_lt (n-v.byteOffset) (width v.element)
  change w.outOfBounds = false ∧ _ ∧ _ ∧ v.byteOffset + w.byteLength ≤ n ∧
    n < v.byteOffset + w.byteLength + v.element.size
  refine ⟨fits.mpr ⟨n,rfl,inside,?_⟩,len,total,by omega,by omega⟩
  simp [w,auto]

theorem at_end (e : Buffer.Element) (buf : ObjectId) (n : Nat) :
    let w : TypedWitness := ⟨o,fixedTypedArray buf e n 0,some n⟩
    w.outOfBounds = false ∧ w.length = 0 ∧ w.byteLength = 0 ∧ w.view.byteOffset = n := by
  simp [TypedWitness.outOfBounds,TypedWitness.length,TypedWitness.byteLength,fixedTypedArray]

end Ecma262.Runtime.TypedJoin
