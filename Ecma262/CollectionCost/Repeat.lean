module

public import Ecma262.Runtime.EnvironmentRecords.Effects
public import Ecma262.Runtime.Conventions

@[expose] public section

namespace Ecma262.CollectionCost.Repeat
open Ecma262.Runtime

variable {σ τ β : Type} {δ : Dispatch} {h f : Heap} {result : Outcome β}

def emit (project : σ → τ) : σ ⊕ β → Program (τ ⊕ β)
  | .inl s => .done (.inl (project s))
  | .inr b => .done (.inr b)

/-- One commuting square of programs per iteration suffices. A projected
state need not uniquely determine the implementation state. Even the
backward direction can start from any representation of that state. -/
theorem simulate (project : σ → τ) (fast : σ → Program (σ ⊕ β)) (slow : τ → Program (τ ⊕ β))
    (commutes : ∀ s, Program.bind (fast s) (emit project) = slow (project s)) (s : σ) :
    Runs δ h (Program.repeatFrom s fast) f result ↔
      Runs δ h (Program.repeatFrom (project s) slow) f result := by
  rw [Conventions.repeat_iff,Conventions.repeat_iff]
  constructor
  · intro run
    refine EnvironmentRecords.iterate
      (fun x st y out => Repeats δ x (project st) slow y out) ?_ ?_ ?_ run
    · intro _ _ st _ step
      apply Repeats.stop
      rw [← commutes]
      exact step.bind_normal .done
    · intro _ _ st _ step
      apply Repeats.abrupt
      rw [← commutes]
      exact step.bind_abrupt
    · intro _ _ _ st _ _ step tail
      refine .more ?_ tail
      rw [← commutes]
      exact step.bind_normal .done
  · intro run
    let P := fun (x : Heap) (q : τ) (y : Heap) (out : Outcome β) =>
      ∀ st, project st = q → Repeats δ x st fast y out
    have back : P h (project s) f result := by
      refine EnvironmentRecords.iterate P ?_ ?_ ?_ run
      · intro _ _ _ _ step st eq
        rw [← eq,← commutes,Conventions.question_iff] at step
        rcases step with ⟨_,a,one,last⟩|⟨_,_,bad⟩
        · cases a <;> cases last
          exact .stop one
        · contradiction
      · intro _ _ _ _ step st eq
        rw [← eq,← commutes,Conventions.question_iff] at step
        rcases step with ⟨_,a,_,last⟩|⟨_,one,e⟩
        · cases a <;> cases last
        · cases e; exact .abrupt one
      · intro _ _ _ _ _ _ step tail st eq
        rw [← eq,← commutes,Conventions.question_iff] at step
        rcases step with ⟨_,a,one,last⟩|⟨_,_,bad⟩
        · cases a <;> cases last
          exact .more one (tail _ rfl)
        · contradiction
    exact back s rfl

end Ecma262.CollectionCost.Repeat
