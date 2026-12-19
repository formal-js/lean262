module

public import Ecma262.Runtime.ArrayPublic
public import Ecma262.Runtime.RegExpReplaceAudit.Match

@[expose] public section

namespace Ecma262.Runtime.ArrayPublic
open ReferenceRecords RegExpReplaceAudit

/-- One ToObject operation followed by a live length lookup and
conversion. Later callbacks can mutate that object, but the integer
returned here is the methods' original length snapshot. -/
def receiver (δ : Dispatch) (r : Realm) (recv : Value) : Effect (ObjectId × Nat) :=
  followed (objectFor r recv) fun o =>
    followed (readLength δ r o lengthKey) fun n => success (o,n)

variable {r : Realm} {δ : Dispatch} {h z : Heap} {o : ObjectId} {n : Nat} {recv : Value}

theorem run_receiver : run δ (ArrayFn.receiver r recv) = receiver δ r recv := by
  simp only [ArrayFn.receiver,receiver,Bind.bind,pure,run_bind,run_done,run_object,
    show ∀ x, run δ (lengthOfArrayLike r x) = readLength δ r x lengthKey from fun _ => run_length]

theorem receiver_ok : receiver δ r recv h z (.ok (o,n)) ↔
    ∃ m, objectFor r recv h m (.ok o) ∧ readLength δ r o lengthKey m z (.ok n) := by
  simp only [receiver,followed_ok,success,Except.ok.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨m,_,box,_,_,len,rfl,rfl,rfl⟩
    exact ⟨m,box,len⟩
  · rintro ⟨m,box,len⟩
    exact ⟨m,_,box,_,_,len,rfl,rfl,rfl⟩

theorem bound (ok : receiver δ r recv h z (.ok (o,n))) : n < 2^53 := by
  obtain ⟨_,_,length⟩ := receiver_ok.mp ok
  exact length_bound length

theorem receiver_bound (ok : Runs δ h (ArrayFn.receiver r recv) z (.ok (o,n))) : n < 2^53 := by
  apply bound (δ := δ) (h := h) (r := r) (recv := recv) (o := o) (z := z)
  rw [← run_receiver]
  exact ok

end Ecma262.Runtime.ArrayPublic
