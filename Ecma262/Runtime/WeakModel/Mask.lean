module

public import Ecma262.Runtime.WeakConstructors.Ref
public import Ecma262.Runtime.WeakModel.Identity

@[expose] public section

namespace Ecma262.Runtime.WeakModel
open WeakProcessing
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {δ : Dispatch} {h f : Heap} {xs : Targets} {o : ObjectId}
    {c : Cell} {v : Value} {out : Outcome Value}

/-- A normal dereference of a non-empty slot performs exactly
AddToKeptObjects followed by returning its target. -/
theorem keep_result (normal : δ.maskedTarget v = false) :
    Runs δ h (weakRefDeref (some v)) f out ↔
    Runs δ h (Program.bind (addToKeptObjects v) (fun _ => .done v)) f out := by
  rw [target_iff,Conventions.question_iff]
  simp [WeakConstructors.add_iff,EnvironmentRecords.finish_iff,Dispatch.derefHeap,
    Dispatch.derefResult,normal,WeakConstructors.keep,Program.done]

/-- The dispatcher suffices even for a program that enters the abstract
operation directly. The same relation accounts for ill-branded receivers,
empty slots and a missing heap identity. -/
theorem direct {recv : Value} :
    Runs (obliviousDispatch δ xs) h (weakRefPrototypeDeref recv) f out ↔
      Query.dereference h xs recv = some (f,out) := by
  cases recv <;> try solve
    | simp only [weakRefPrototypeDeref,requireObject,Bind.bind,Program.bind,Program.raise,
        Program.fail,EnvironmentRecords.finish_iff,Query.dereference,Query.invalid,
        Option.some.injEq,Prod.mk.injEq,eq_comm]
  rename_i ref
  cases atRef : h.objects ref with
  | none =>
    simp only [Query.dereference,atRef,Option.map_none,reduceCtorEq,iff_false]
    intro run
    cases run with
    | step cmd _ =>
      obtain ⟨_,found,_⟩ := EnvironmentRecords.evidence cmd
      rw [atRef] at found
      contradiction
  | some cell =>
    rw [WeakConstructors.deref_iff atRef,Query.dereference,atRef,Option.map_some]
    cases slot : cell.weakRefTarget with
    | none => simp [Query.refResult,Query.invalid,eq_comm]
    | some value =>
      cases value with
      | none => simp [Query.refResult,eq_comm]
      | some target =>
        by_cases mem : target ∈ xs <;>
          simp [Query.refResult,Dispatch.derefHeap,Dispatch.derefResult,obliviousDispatch,mem,eq_comm]
        exact fun _ => eq_comm

theorem direct_bind (found : h.objects o = some c) (slot : c.weakRefTarget = some (some v))
    (member : v ∈ xs) (k : Value → Program α) :
    Runs (obliviousDispatch δ xs) h (Program.bind (weakRefPrototypeDeref (.object o)) k) f ans ↔
      Runs (obliviousDispatch δ xs) h (k .undefined) f ans := by
  rw [Conventions.question_iff]
  simp [direct,Query.dereference,found,Query.refResult,slot,member]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,run⟩; exact run
  · exact fun run => ⟨_,_,⟨rfl,rfl⟩,run⟩

/-- No special action constructor is required. An admitted transition
using the raw runtime algorithm takes the undefined branch and its
continuation starts in the same heap. -/
theorem Hypothetical.other_bind {Q : Type u} {p : Continuation Q} {w t}
    (future : Hypothetical p w xs t) {n op uses} {k : Value → Program Value}
    (atIndex : t.action n = some op)
    (code : op.action = .other (Program.bind (weakRefPrototypeDeref (.object o)) k) uses)
    (found : (t.heaps n op.agent).objects o = some c)
    (slot : c.weakRefTarget = some (some v)) (member : p.names.name op.agent v ∈ xs) :
    Runs (obliviousDispatch (p.dispatch op.agent) (p.names.targets op.agent xs))
      (t.heaps n op.agent) (k .undefined) (t.heaps (n+1) op.agent) op.result := by
  have step := future.steps n
  simp only [Advances,atIndex,code,Action.program] at step
  exact (direct_bind found slot (p.names.mem_targets.mpr member) k).mp step.2.2.2

end Ecma262.Runtime.WeakModel
