module

public import Ecma262.SumProof.Iterator

@[expose] public section

namespace Ecma262.Runtime.IteratorAbrupt
open SumProof

variable {δ : Dispatch} {h final : Heap} {r : Realm} {it : IteratorRecord}
    {out : Outcome α} {work : Program α}

/-- A local exception receives its object before cleanup. The identity
survives all effects of IteratorClose, including a second exception. -/
def Fresh (δ : Dispatch) (r : Realm) (it : IteratorRecord) (err : Fault)
    (start finish : Heap) (out : Outcome α) : Prop :=
  ∃ obj, start.objects obj = none ∧ out = .error (.thrown (.object obj)) ∧
    ∃ answer, Runs δ (start.set obj (errorCell (r.errorProto (.native err))))
      (cleanup r it) finish answer

def After (δ : Dispatch) (r : Realm) (it : IteratorRecord) (mid final : Heap)
    (out : Outcome α) : Outcome α → Prop
  | .ok x => final = mid ∧ out = .ok x
  | .error (.thrown v) => out = .error (.thrown v) ∧
      ∃ answer, Runs δ mid (cleanup r it) final answer
  | .error (.fault e) => Fresh δ r it e mid final out
  | .error (.returned v) => Runs δ mid (it.close r (.error (.returned v))) final out

theorem on_abrupt :
    Runs δ h (it.onAbrupt r work) final out ↔
      ∃ mid answer, Runs δ h work mid answer ∧ After δ r it mid final out answer := by
  unfold IteratorRecord.onAbrupt
  constructor
  · intro run
    obtain ⟨mid,reply,head,tail⟩ := Conventions.steps_iff.mp run
    obtain ⟨answer,rfl,initial⟩ := (captured_iff _ _).mp head
    refine ⟨mid,answer,initial,?_⟩
    rcases answer with e|x
    case ok => cases tail; exact ⟨rfl,rfl⟩
    cases e with
    | fault e => exact (close_error_iff _ _ _ _).mp tail
    | thrown v => exact (close_iff _ _ _ _).mp tail
    | returned v => exact tail
  · rintro ⟨mid,answer,head,tail⟩
    apply head.capture.bind_normal
    rcases answer with e|x
    case ok => obtain ⟨rfl,rfl⟩ := tail; exact .done
    cases e with
    | fault e => exact (close_error_iff _ _ _ _).mpr tail
    | thrown v => exact (close_iff _ _ _ _).mpr tail
    | returned v => exact tail

theorem nonobject {item : Value} (bad : item.kind ≠ .object)
    (adder : Value → Value → Program Unit) {reply : Outcome (Unit ⊕ Unit)} :
    Runs δ h (consumeEntry r it item adder) final reply ↔ Fresh δ r it .typeError h final reply := by
  have eq : consumeEntry r it item adder = closeWithError r it .typeError := by
    cases item <;> first | rfl | exact (bad rfl).elim
  rw [eq]
  exact close_error_iff ..

theorem overflow [DecidableEq α] {n : Nat} (large : 2^53-1 ≤ n)
    (callback : Value) (coerce : Value → Program α) (groups : Groups α)
    {reply : Outcome ((Nat × Groups α) ⊕ Groups α)} :
    Runs δ h (groupByStep r it callback coerce (n,groups)) final reply ↔
      Fresh δ r it .typeError h final reply := by
  simp only [groupByStep,large,ite_true]
  exact close_error_iff ..

end Ecma262.Runtime.IteratorAbrupt
