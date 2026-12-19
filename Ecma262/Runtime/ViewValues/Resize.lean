module

public import Ecma262.Runtime.ViewValues.Scalar
public import Ecma262.Runtime.BufferConstructors.Resize

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ViewValues
open ReferenceRecords
open OperatorsAudit (coercion)
open WeakConstructors (Entry enter)
open Memory
open BufferConstructors.Resize (updated)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

/-- A resizable ArrayBuffer passed as an index or value can change its
own length in ordinary ECMAScript. This configuration uses
`buf[Symbol.toPrimitive] = undefined; buf.valueOf = buf.resize`.
The call has no arguments, so ToIndex(undefined) requests zero bytes. -/
structure Reentrant (r : Realm) (h : Heap) (buf fn : ObjectId) (c : Cell)
    (b : BufferSlots) (xs : Bytes) (cap : Nat) : Prop where
  live : h.objects buf = some c
  plain : c.flavor = .ordinary
  untyped : c.typedArray = none
  slot : c.buffer = some b
  localData : b.data = some (.localBytes xs)
  size : b.byteLength = xs.length
  maximum : b.maxByteLength = some cap
  exotic : c.base.own (.sym r.options.toPrimitiveSymbol) = some ⟨.data .undefined true,true,true⟩
  ordinary : c.base.own valueOfKey = some ⟨.data (.object fn) true,true,true⟩
  resize : Entry r h fn (.arrayBuffer .resize) (lit "resize") 1 false

variable {r : Realm} {h : Heap} {o buf fn : ObjectId} {c cv : Cell}
  {b : BufferSlots} {xs : Bytes} {cap : Nat} {k : ViewElement}
local notation "dispatch" => ecmaDispatch r
local notation "shrunk" => BufferConstructors.Resize.store h buf c b xs 0

theorem Reentrant.entered (x : Reentrant r h buf fn c b xs cap) (id : ObjectId) :
    Reentrant r (enter h r id) buf fn c b xs cap :=
  { x with live := x.live, resize := x.resize.after rfl }

theorem Reentrant.call_resize (x : Reentrant r h buf fn c b xs cap) :
    Runs dispatch h (invoke fn (.call (.object buf) [])) shrunk (.ok .undefined) := by
  let inner := enter h r fn
  have ordinary : b.isShared = false := by simp [BufferSlots.isShared,x.localData]
  have body : Runs dispatch inner (resizeArrayBuffer r (.object buf) .undefined)
      (BufferConstructors.Resize.store inner buf c b xs 0) (.ok .undefined) := by
    rw [BufferConstructors.Resize.after_receiver (h := inner) x.live x.slot ordinary x.maximum]
    change Runs _ _ (BufferConstructors.Resize.checked buf 0) _ _
    rw [BufferConstructors.Resize.checked_iff (h := inner) x.live x.slot x.localData x.size x.maximum rfl]
    rw [ite_eq_left ⟨Nat.zero_le _,by decide,rfl⟩]
    exact ⟨rfl,rfl⟩
  have called : Runs dispatch h (call (.object fn) (.object buf) []) shrunk (.ok .undefined) :=
    x.resize.call_iff.mpr (withContext_restores _ h
      (BufferConstructors.Resize.store inner buf c b xs 0) _ _ _ (body.expose_normal r))
  obtain ⟨f,seen,_,_,enabled,_⟩ := x.resize.live
  change Runs _ _ (Program.bind (read fn) (fun obj =>
    if obj.callable then invoke fn (.call (.object buf) []) else .raise .typeError)) _ _ at called
  rw [CollectionKeys.Methods.read_at seen,enabled,ite_eq_left rfl] at called
  exact called

private theorem Reentrant.property (x : Reentrant r h buf fn c b xs cap)
    {key : Key} {v : Value} (yes : c.base.own key = some ⟨.data v true,true,true⟩) :
    ReferenceRecords.method dispatch buf (.get key (.object buf)) h h (.ok v) := by
  rw [← run_invoke]
  exact (ProxyAudit.exact_data (initial := r) (opts := {}) (policy := none) (host := {})
    x.live (by simp [ecmaDispatch,runtimeDispatch,objectDispatch,x.plain,x.untyped,ordinaryBody])
    yes (.object buf)).run

theorem Reentrant.index (x : Reentrant r h buf fn c b xs cap) :
    coercion dispatch (toIndex r.options (.object buf)) h shrunk (.ok 0) := by
  obtain ⟨f,seen,_,_,enabled,_⟩ := x.resize.live
  refine .inl ⟨h,.undefined,x.property x.exotic,
    .inl ⟨h,.object fn,x.property x.ordinary,.inl ⟨h,f,⟨_,seen,rfl,rfl⟩,?_⟩⟩⟩
  simp only [enabled]
  refine .inl ⟨_,.undefined,?_,⟨rfl,rfl⟩⟩
  rw [← run_invoke]; exact x.call_resize

theorem Reentrant.number (x : Reentrant r h buf fn c b xs cap) :
    coercion dispatch (toNumber r.options (.object buf)) h shrunk (.ok .nan) := by
  obtain ⟨f,seen,_,_,enabled,_⟩ := x.resize.live
  refine .inl ⟨h,.undefined,x.property x.exotic,
    .inl ⟨h,.object fn,x.property x.ordinary,.inl ⟨h,f,⟨_,seen,rfl,rfl⟩,?_⟩⟩⟩
  simp only [enabled]
  refine .inl ⟨_,.undefined,?_,⟨rfl,rfl⟩⟩
  rw [← run_invoke]; exact x.call_resize

theorem Reentrant.bigint (x : Reentrant r h buf fn c b xs cap) :
    coercion dispatch (toBigInt r.options (.object buf)) h shrunk (.error (.fault .typeError)) := by
  obtain ⟨f,seen,_,_,enabled,_⟩ := x.resize.live
  refine .inl ⟨h,.undefined,x.property x.exotic,
    .inl ⟨h,.object fn,x.property x.ordinary,.inl ⟨h,f,⟨_,seen,rfl,rfl⟩,?_⟩⟩⟩
  simp only [enabled]
  refine .inl ⟨_,.undefined,?_,⟨rfl,rfl⟩⟩
  rw [← run_invoke]; exact x.call_resize

/-- For a read, use the buffer as the index. For a write, use it as
the value at index zero. -/
def arguments (wr : Bool) (buf : ObjectId) : List Value :=
  if wr then [.undefined,.object buf] else [.object buf]

def boundsFault (start : Nat) (span : Option Nat) :=
  if start = 0 ∧ (span = none ∨ span = some 0) then Fault.rangeError else .typeError

def resizeFault (wr : Bool) (k : ViewElement) (start : Nat) (span : Option Nat) :=
  if wr ∧ (k = .i64 ∨ k = .u64) then Fault.typeError else boundsFault start span

variable {start : Nat} {span : Option Nat} {wr : Bool}

private theorem reduced (o buf : ObjectId) (start : Nat) (span : Option Nat) (k : ViewElement) :
    checkedViewIndex ⟨o,⟨buf,start,span⟩,some 0⟩ 0 k.type = .error (boundsFault start span) := by
  have size : 0 < k.type.size := by cases k <;> decide
  cases span with
  | none =>
    cases start <;> simp [checkedViewIndex,boundsFault,DataViewWitness.outOfBounds,getViewByteLength,size]
  | some n =>
    cases start <;> cases n <;>
      simp [checkedViewIndex,boundsFault,DataViewWitness.outOfBounds,getViewByteLength,size]

private theorem after_resize
    (live : h.objects o = some cv) (slot : cv.dataView = some ⟨buf,start,span⟩) (diff : o ≠ buf)
    (k : ViewElement) (value : Option Numeric) (le : Bool) :
    resume dispatch o ⟨buf,start,span⟩ k 0 value le shrunk =
      failure (boundsFault start span) shrunk := by
  have seen : (shrunk).objects o = some cv := (Heap.get_other _ _ _ _ diff).trans live
  have found : (shrunk).objects buf = some {c with buffer := some (updated b xs 0)} := Heap.get_set ..
  exact local_error seen slot found (b := updated b xs 0) rfl rfl (reduced o buf start span k)

/-- In the BigInt setter case, the resize completes before ToBigInt of
undefined fails. All other cases recheck the new zero length, distinguishing
a still-valid empty view from one that has become out of bounds. -/
theorem Reentrant.invalidated (x : Reentrant r h buf fn c b xs cap)
    (live : h.objects o = some cv) (slot : cv.dataView = some ⟨buf,start,span⟩) (diff : o ≠ buf)
    (wr : Bool) (k : ViewElement) :
    Runs dispatch h (dataViewMethod r (scalar wr k) (.object o) (arguments wr buf))
      shrunk (.error (.fault (resizeFault wr k start span))) := by
  rw [scalar_iff live slot]
  cases wr with
  | false =>
    refine .inr ⟨_,_,x.index,.inr ⟨shrunk,none,⟨rfl,rfl⟩,?_⟩⟩
    rw [after_resize live slot diff]
    exact ⟨rfl,rfl⟩
  | true =>
    refine .inr ⟨h,0,⟨rfl,rfl⟩,?_⟩
    by_cases big : k = .i64 ∨ k = .u64
    · refine .inl ⟨.fault .typeError,?_,by simp [resizeFault,big]⟩
      simp only [operand,convert,ite_true,big]
      exact .inr ⟨_,.inr ⟨_,x.bigint,rfl⟩,rfl⟩
    · refine .inr ⟨shrunk,some (.number .nan),?_,?_⟩
      · simp only [operand,convert,ite_true,big,ite_false]
        exact .inl ⟨_,_,.inl ⟨_,_,x.number,rfl,rfl⟩,rfl,rfl⟩
      · rw [after_resize live slot diff]
        exact ⟨rfl,by simp [resizeFault,big]⟩

/-- The full inherited method invocation, including the nested resize
built-in, materialization of the error object on the changed heap, and
restoration of both callers' execution contexts. -/
theorem Reentrant.public {base : Heap} {err : ObjectId} (x : Reentrant r h buf fn c b xs cap)
    (ins : ViewConstructors.Installed r base) (frame : ViewConstructors.Intact r base h)
    (live : h.objects o =
      some (ViewConstructors.filled r.dataViewProto ⟨buf,start,span⟩))
    (diff : o ≠ buf) (fresh : h.objects err = none) (wr : Bool) (k : ViewElement) :
    Runs dispatch h (access o (scalar wr k) (.object o) (arguments wr buf))
      ((shrunk).set err (errorCell (r.errorProto (.native (resizeFault wr k start span)))))
      (.error (.thrown (.object err))) := by
  obtain ⟨id,_,run⟩ := inherited (initial := r) (opts := {}) (host := {}) (policy := none)
    ins frame live (scalar wr k)
  apply (run _ _ _).mpr
  let changed := BufferConstructors.Resize.store (enter h r id) buf c b xs 0
  have ne : err ≠ buf := by rintro rfl; rw [x.live] at fresh; contradiction
  have free : changed.objects err = none := (Heap.get_other _ _ _ _ ne).trans fresh
  refine ⟨changed,_,.fault (resizeFault wr k start span),?_,⟨err,free,rfl,rfl⟩,rfl⟩
  rw [← run_method]
  exact (x.entered id).invalidated live rfl diff wr k

end Ecma262.Runtime.ViewValues
