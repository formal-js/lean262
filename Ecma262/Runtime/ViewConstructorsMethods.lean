module

public import Ecma262.Runtime.ViewConstructorsChanges

@[expose] public section

namespace Ecma262.Runtime.ViewConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open WeakConstructors (enter)
variable {δ : Dispatch} {r : Realm} {h mid base final : Heap} {o p buf nt : ObjectId}
  {c backing : Cell} {b : BufferSlots} {v : DataViewSlots} {w : DataViewWitness}
  {order : Memory.Order} {n j start len : Nat} {limit : Option Nat}
variable {kind : ViewElement} {offset little value : Value} {num : Numeric}
variable {observed : Heap} {reason : Fault} {err : ObjectId} {args : List Value}

/-- The same view slots are used before and after the conversions.
Only the post-conversion cached length affects bounds checking. -/
theorem get_after (found : h.objects o = some c) (slot : c.dataView = some v)
    (index : Runs δ h (interpret (toIndex r.options offset)) mid (.ok j))
    (record : Runs δ mid (makeDataViewWithBufferWitnessRecord o .unordered)
      observed (.ok ⟨o,v,limit⟩))
    (read : Runs δ observed (readAt v kind j (little.toBoolean r.options.web)
      ⟨o,v,limit⟩) final out) :
    Runs δ h (getViewValue r (.object o) offset little kind.type) final out :=
  (get_iff found slot).mpr (index.bind_normal (record.bind_normal read))

theorem set_after (found : h.objects o = some c) (slot : c.dataView = some v)
    (index : Runs δ h (interpret (toIndex r.options offset)) mid (.ok j))
    (convert : Runs δ mid (typedArrayConvert r kind.type value) base (.ok num))
    (record : Runs δ base (makeDataViewWithBufferWitnessRecord o .unordered)
      observed (.ok ⟨o,v,limit⟩))
    (write : Runs δ observed (writeAt v kind j num (little.toBoolean r.options.web)
      ⟨o,v,limit⟩) final out) :
    Runs δ h (setViewValue r (.object o) offset little kind.type value) final out :=
  (set_iff found slot).mpr (index.bind_normal (convert.bind_normal (record.bind_normal write)))

def Thrown (r : Realm) (h : Heap) (o err : ObjectId) (op : DataViewMethod)
    (args : List Value) (reason : Fault) : Prop :=
  ∃ fn, Runs (ecmaDispatch r) h (get o (.str op.name)) h (.ok (.object fn)) ∧
    Runs (ecmaDispatch r) h (call (.object fn) (.object o) args)
      (h.set err (errorCell (r.errorProto (.native reason)))) (.error (.thrown (.object err)))

theorem Pair.fault (pair : Pair r h mid o v c b) (op : DataViewMethod)
    (method : arity op = some n) (fresh : mid.objects err = none)
    (run : ∀ fn, Runs (ecmaDispatch r) (enter mid r fn) (dataViewMethod r op (.object o) args)
      (enter mid r fn) (.error (.fault reason))) :
    Thrown r mid o err op args reason := by
  obtain ⟨fn,_,lookup,entry⟩ := pair.installed.accessible
    (initial := r) (opts := {}) (host := {}) (policy := none) pair.frame pair.live op method
  exact ⟨fn,lookup,invoke_fault (final := enter mid r fn) entry fresh (run fn)⟩

theorem Pair.get_fault (pair : Pair r h mid o v c b) (plain : b.growable = false)
    (small : j < 2^53) (bad : checkedViewIndex ⟨o,v,cache b⟩ j kind.type = .error reason)
    (fresh : mid.objects err = none) :
    Thrown r mid o err (.get kind) [number j] reason := by
  apply pair.fault _ (n := 1) (by cases kind <;> rfl) fresh
  intro fn
  rw [get_method]
  refine get_after (h := enter mid r fn) (v := v) (kind := kind) pair.live rfl
    (BufferConstructors.numeric r small) (local_witness (h := enter mid r fn) pair.live
    rfl pair.found pair.slot plain) ?_
  rw [read_failure (kind := kind) bad]
  exact .done

def neutral (k : ViewElement) : Numeric :=
  if k.type.big then .bigint 0 else .number .zero

theorem convert_neutral (r : Realm) (k : ViewElement) :
    Runs δ h (typedArrayConvert r k.type (typedValue (neutral k))) h (.ok (neutral k)) := by
  cases k <;> exact .done

theorem Pair.set_fault (pair : Pair r h mid o v c b) (plain : b.growable = false)
    (small : j < 2^53) (bad : checkedViewIndex ⟨o,v,cache b⟩ j kind.type = .error reason)
    (fresh : mid.objects err = none) :
    Thrown r mid o err (.set kind) [number j,typedValue (neutral kind)] reason := by
  apply pair.fault _ (n := 2) (by cases kind <;> rfl) fresh
  intro fn
  rw [set_method]
  apply Runs.bind_abrupt (h' := enter mid r fn)
  refine set_after (h := enter mid r fn) (v := v) (kind := kind) pair.live rfl
    (BufferConstructors.numeric r small) (convert_neutral r kind)
    (local_witness (h := enter mid r fn) pair.live rfl pair.found pair.slot plain) ?_
  rw [write_failure (kind := kind) bad]
  exact .done

theorem Pair.invalid_access (pair : Pair r h mid o v c b) (plain : b.growable = false)
    (small : j < 2^53) (off : ¬ Fits ⟨o,v,cache b⟩) (fresh : mid.objects err = none)
    (k : ViewElement) :
    Thrown r mid o err (.get k) [number j] .typeError ∧
    Thrown r mid o err (.set k) [number j,typedValue (neutral k)] .typeError :=
  ⟨pair.get_fault plain small (invalid _ off j k.type).2.2 fresh,
    pair.set_fault plain small (invalid _ off j k.type).2.2 fresh⟩

theorem Pair.beyond_end (pair : Pair r h mid o v c b) (plain : b.growable = false)
    (small : j < 2^53) (inside : Fits ⟨o,v,cache b⟩) (fresh : mid.objects err = none)
    (k : ViewElement) (over : (DataViewWitness.mk o v (cache b)).byteLength < j + k.type.size) :
    Thrown r mid o err (.get k) [number j] .rangeError ∧
    Thrown r mid o err (.set k) [number j,typedValue (neutral k)] .rangeError := by
  have bad := in_range inside j k.type
  rw [ite_eq_right (Nat.not_le.mpr over)] at bad
  exact ⟨pair.get_fault plain small bad fresh,pair.set_fault plain small bad fresh⟩

end Ecma262.Runtime.ViewConstructors
