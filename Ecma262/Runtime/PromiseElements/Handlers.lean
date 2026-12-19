module

public import Ecma262.Runtime.PromiseElements.Ledger

@[expose] public section

namespace Ecma262.Runtime.PromiseElements
open ReferenceRecords PromiseAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1350000
variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {h f : Heap} {cap : PromiseCapability} {results gate : RecordId}
    {index remaining : Nat} {items : List Value} {reject : Bool} {v : Value}
    {yes no o fn : ObjectId}
local notation "dispatch" => ecmaDispatch initial opts host policy

def handlers (h : Heap) (r : Realm) (cap : PromiseCapability)
    (results gate : RecordId) (index : Nat) (yes no : ObjectId) :=
  let op := fun flag => PromiseClosure.element .allSettled cap results gate index flag
  close (close (store h gate (.called false)) r yes (op false) 1) r no (op true) 1

theorem create_handlers (r : Realm) (cap : PromiseCapability) (results : RecordId) (index : Nat)
    (unused : h.promiseRecords gate = none)
    (a : h.objects yes = none) (b : h.objects no = none) (ne : yes ≠ no) :
    Runs dispatch h (PromiseCombinators.callbacks r .allSettled cap results index)
      (handlers h r cap results gate index yes no) (.ok (yes,no)) := by
  rw [←run,run_callbacks,exact_callbacks]
  refine .inl ⟨_,gate,⟨_,unused,rfl,rfl⟩,.inl ⟨_,yes,⟨_,a,rfl,rfl⟩,
    .inl ⟨_,no,⟨_,?_,rfl,rfl⟩,rfl,rfl⟩⟩⟩
  exact (unchanged _ _ _ _ _ ne.symm).trans b

def delivered (h : Heap) (r : Realm) (results gate : RecordId) (index remaining : Nat)
    (items : List Value) (o : ObjectId) (reject : Bool) (v : Value) :=
  updated (publish (reserve h gate) r o reject v) results items index (.object o) remaining

/-- A first invocation through real ECMAScript [[Call]] with arbitrary
receiver and arity. Before the final count, the only new object is
the status record. Caller contexts are restored. -/
theorem deliver (code : Code r h fn (.promiseClosure (.element .allSettled cap results gate index reject)))
    (unused : h.promiseRecords gate = some (.called false))
    (found : h.promiseRecords results = some (.results items (remaining+2)))
    (valid : index < items.length) (free : h.objects o = none) (recv : Value) (args : List Value) :
    Runs dispatch h (call (.object fn) recv args)
      (delivered h r results gate index (remaining+1) items o reject (argument args 0))
      (.ok .undefined) := by
  rw [code.call_iff]
  change Runs dispatch h (active r fn (promiseElement r .allSettled cap results gate index
    reject (argument args 0))) _ _
  rw [active,GlobalAudit.restored]
  have openGate : (entered r fn h).promiseRecords gate = some (.called false) := unused
  have live : (entered r fn h).promiseRecords results = some (.results items (remaining+2)) := found
  simp only [BufferConstructors.exposed_ok]
  refine ⟨delivered (entered r fn h) r results gate index (remaining+1) items o reject
    (argument args 0),?_,rfl⟩
  exact (pending openGate live valid).mpr ⟨_,.object o,⟨o,free,rfl,rfl⟩,rfl,rfl⟩

/-- Either handler, including the opposite one, is inert after the first
delivery. This conclusion is about full public calls, not record reads. -/
theorem after_delivery {other : Bool} {recv : Value} {args : List Value} {out : Outcome Value}
    (code : Code r h fn (.promiseClosure (.element .allSettled cap results gate index other)))
    (distinct : gate ≠ results) (free : h.objects o = none) :
    let z := delivered h r results gate index remaining items o reject v
    Runs dispatch z (call (.object fn) recv args) f out ↔ f = z ∧ out = .ok .undefined := by
  intro z
  obtain ⟨c,found,flavor,owner,callable⟩ := code.live
  have ne : fn ≠ o := by rintro rfl; rw [free] at found; cases found
  have same : z.objects fn = some c := by
    simp only [z,delivered,updated,store,publish,Heap.get_other _ _ _ _ ne,reserve,found]
  have used : z.promiseRecords gate = some (.called true) := by
    simp only [z,delivered,updated,store,ite_eq_right distinct]
    exact stored ..
  exact repeated (r := r) (kind := .allSettled) (cap := cap) (results := results) (index := index)
    (reject := other) ⟨_,same,flavor,owner,callable⟩ used

end Ecma262.Runtime.PromiseElements
