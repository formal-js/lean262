module

public import Ecma262.Runtime.ArrayFrom.Closing

@[expose] public section

namespace Ecma262.Runtime.ArrayFrom
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items mapper thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

variable {a : Source} {j : Nat}

/-- A write at any index can be inspected with its entire input and output
heaps, the exact preceding trace, and the remaining writes. Use next_iff
on the middle step to recover the callback arguments and property write. -/
theorem Writes.atIndex (steps : Writes δ a h i len final) (lt : j < len) :
    ∃ m z, Writes δ a h i j m ∧ turn δ a (i+j) m z (.ok (.inl (i+j+1))) ∧
      Writes δ a z (i+j+1) (len-j-1) final := by
  induction steps generalizing j with
  | nil => omega
  | @cons h mid last i n step rest ih =>
    cases j with
    | zero => exact ⟨_,_,.nil,step,rest⟩
    | succ j =>
      obtain ⟨m,z,front,act,back⟩ := ih (j := j) (by omega)
      exact ⟨m,z,.cons step front,
        by simpa only [Nat.add_assoc,Nat.add_comm 1 j] using act,
        by simpa only [Nat.add_assoc,Nat.add_comm 1 j,Nat.succ_sub_succ_eq_sub] using back⟩

/-- Normal completion always needs a separate final IteratorStepValue.
The bound on the number of writes is strict: at the limit even an
already-exhausted iterator is closed without testing it again. -/
theorem iterable_ok : iterable δ a h final (.ok v) ↔
    ∃ count m, Writes δ a h 0 count m ∧ count < 2^53-1 ∧
      ∃ k exhausted, Index.Spelling k count ∧
        ArgumentAudit.stepValue δ a.realm a.it m exhausted (.ok none) ∧
        finish δ a.array count exhausted final (.ok v) := by
  simp only [iterable,drain_iff,terminal,Nat.zero_add,done_iff]

theorem custom {size : Option Nat} (found : h.objects fn = some c) (yes : c.constructor = true) :
    Runs δ h (arrayFromTarget r (.object fn) size) final out ↔
      Runs δ h (construct fn (size.toList.map fun (n : Nat) => .number (.ofInt n))) final out := by
  change run δ _ _ _ _ ↔ run δ _ _ _ _
  rw [run_target,construct,run_invoke]
  cases size <;> simp [target,slot,objectSlot,followed,success,found,ArgumentAudit.expectObject] <;> grind

/-- No coercion or iterator lookup is performed for a null mapper.
The public call throws the TypeError of the method's own realm. -/
theorem Installed.rejected (ins : Installed r h) (ctor items : Value) :
    Runs (ecmaDispatch caller opts host policy) h (publicCall r (lit "from") ctor [items,.null])
        final out ↔ ∃ err, h.objects err = none ∧
        final = h.set err (errorCell (r.errorProto (.native .typeError))) ∧
        out = .error (.thrown (.object err)) := by
  obtain ⟨fn,link⟩ := ins.methods .fromItems
  rw [ins.fromItems link]
  have bad : ArrayFrom.fromItems (ecmaDispatch caller opts host policy) r ctor items .null .undefined =
      ReferenceRecords.failure .typeError := by
    simp only [ArrayFrom.fromItems,validate,reduceCtorEq,ite_false,slot,followed_success,Bool.false_eq_true]
    funext h final out
    simp [followed,ReferenceRecords.failure,and_assoc]
  have body : argument [items,.null] 0 = items := rfl
  cases out with
  | ok v =>
    simp [ArrayPublic.observe,body,show argument [items,.null] 1 = .null from rfl,
      show argument [items,.null] 2 = .undefined from rfl,bad,ReferenceRecords.failure]
  | error e =>
    simp only [ArrayPublic.observe,body,show argument [items,.null] 1 = .null from rfl,
      show argument [items,.null] 2 = .undefined from rfl,bad,ReferenceRecords.failure]
    constructor
    · rintro ⟨_,_,_,⟨rfl,eq⟩,pub,back⟩
      cases eq
      obtain ⟨id,free,rfl,rfl⟩ := pub
      exact ⟨_,free,back,rfl⟩
    · rintro ⟨id,free,rfl,eq⟩; cases eq
      exact ⟨_,_,_,⟨rfl,rfl⟩,⟨id,free,rfl,rfl⟩,rfl⟩

end Ecma262.Runtime.ArrayFrom
