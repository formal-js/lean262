module

public import Ecma262.Runtime.ViewConstructorsBytes

@[expose] public section

namespace Ecma262.Runtime.ViewConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open Memory Buffer
open WeakConstructors (enter)
variable {δ : Dispatch} {r : Realm} {h mid base final : Heap} {o p buf nt : ObjectId}
  {c backing : Cell} {b : BufferSlots} {v : DataViewSlots} {w : DataViewWitness}
  {order : Memory.Order} {n j start len : Nat} {limit : Option Nat}
variable {xs : Bytes} {k : ViewElement} {num : Numeric} {le : Bool}

theorem within (bytes : b.data = some (.localBytes xs)) (size : b.byteLength = xs.length)
    (ok : checkedViewIndex ⟨o,v,cache b⟩ j k.type = .ok start) :
    start + k.type.size ≤ xs.length := by
  obtain ⟨n,len,_,_,bound⟩ := address (kind := k) ok
  have eq : cache b = some xs.length := by simp [cache,BufferSlots.detached,bytes,size]
  exact (Option.some.inj (len.symm.trans eq)) ▸ bound

theorem simple (bytes : b.data = some (.localBytes xs)) : b.growable = false := by
  simp [BufferSlots.growable,BufferSlots.isShared,bytes]

def Success (r : Realm) (h final : Heap) (o : ObjectId) (op : DataViewMethod)
    (args : List Value) (result : Value) : Prop :=
  ∃ fn, Runs (ecmaDispatch r) h (get o (.str op.name)) h (.ok (.object fn)) ∧
    Runs (ecmaDispatch r) h (call (.object fn) (.object o) args) final (.ok result)

/-- An actual lookup followed by a call. The return value is the
numeric decoding of the exact byte slice at the checked address. -/
theorem Pair.get (pair : Pair r h mid o v c b) (bytes : b.data = some (.localBytes xs))
    (size : b.byteLength = xs.length) (small : j < 2^53)
    (ok : checkedViewIndex ⟨o,v,cache b⟩ j k.type = .ok start) (le : Bool) :
    Success r mid mid o (.get k) [number j,.boolean le]
      (typedValue (decoded xs start k.type (endianFlag k le) (within (k := k) bytes size ok))) := by
  obtain ⟨fn,_,lookup,entry⟩ := pair.installed.accessible
    (initial := r) (opts := {}) (host := {}) (policy := none)
    pair.frame pair.live (.get k) (n := 1) (by cases k <;> rfl)
  refine ⟨fn,lookup,invoke_ok (final := enter mid r fn) entry ?_⟩
  rw [get_method]
  refine get_after (h := enter mid r fn) (v := v) (kind := k) pair.live rfl
    (BufferConstructors.numeric r small)
    (local_witness (h := enter mid r fn) pair.live rfl pair.found pair.slot (simple bytes)) ?_
  rw [little_flag _ _ _ _ le rfl,read_success (kind := k) ok]
  apply Runs.bind_normal (decode (h := enter mid r fn) pair.found pair.slot bytes
    (within (k := k) bytes size ok))
  exact .done

/-- The same view and buffer identities survive a successful write.
The byte payload is encoded with the chosen endianness and element type. -/
theorem Pair.set (pair : Pair r h mid o v c b) (bytes : b.data = some (.localBytes xs))
    (size : b.byteLength = xs.length) (small : j < 2^53)
    (ok : checkedViewIndex ⟨o,v,cache b⟩ j k.type = .ok start) (le : Bool)
    (matchType : k.type.compatible num) :
    let updated := written (ecmaDispatch r).host.agent b xs start k.type num (endianFlag k le) matchType
    let last := mid.set v.buffer {c with buffer := some updated}
    Success r mid last o (.set k) [number j,typedValue num,.boolean le] .undefined ∧
    Pair r h last o v {c with buffer := some updated} updated := by
  intro updated last
  obtain ⟨fn,_,lookup,entry⟩ := pair.installed.accessible
    (initial := r) (opts := {}) (host := {}) (policy := none)
    pair.frame pair.live (.set k) (n := 2) (by cases k <;> rfl)
  let inside := enter mid r fn
  let out := inside.set v.buffer {c with buffer := some updated}
  refine ⟨⟨fn,lookup,invoke_ok (final := out) entry ?_⟩,pair.update updated⟩
  rw [set_method]
  apply Runs.bind_normal (h' := out) (a := ())
  · refine set_after (h := inside) (v := v) (kind := k) pair.live rfl
      (BufferConstructors.numeric r small) (compatible r matchType)
      (local_witness (h := inside) pair.live rfl pair.found pair.slot (simple bytes)) ?_
    rw [little_flag _ _ _ _ le rfl,write_success (kind := k) ok]
    exact encode (h := inside) pair.found pair.slot bytes (within (k := k) bytes size ok) matchType
  · exact .done

end Ecma262.Runtime.ViewConstructors
