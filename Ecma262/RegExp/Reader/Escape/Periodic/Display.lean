module

public import Ecma262.RegExp.Reader.Escape.Periodic.Certificate

@[expose] public section

namespace Ecma262.RegExp.Reader
open Respell

def display (slots : Slots) (budget : Nat := 200000) (prior : Option JSString := none) :
    Option {s : JSString // EscapePattern slots s} :=
  match displayOrCompact slots budget prior with
  | some proof => some proof
  | none => Periodic.fallback slots budget prior

variable {slots : Slots} {budget next : Nat} {prior : Option JSString} {s : JSString}

theorem display_iff :
    (display slots budget prior).map Subtype.val = some s ↔
      (displayOrCompact slots budget prior).map Subtype.val = some s ∨
      (displayOrCompact slots budget prior = none ∧ Periodic.propose slots prior = some s ∧
        Periodic.Certified slots s) := by
  unfold display
  split
  · rename_i eq; simp [eq]
  · rename_i eq; rw [Periodic.fallback_iff]; simp [eq]

theorem display_preserves (pass : (displayOrCompact slots budget prior).isSome = true) :
    display slots budget prior = displayOrCompact slots budget prior := by
  unfold display
  cases eq : displayOrCompact slots budget prior <;> simp [eq] at pass ⊢

theorem display_budget (slots : Slots) (budget next : Nat) (prior : Option JSString) :
    display slots budget prior = display slots next prior := by
  have same : (fun s => Periodic.certify slots s budget) =
      (fun s => Periodic.certify slots s next) := funext fun _ => Subsingleton.elim ..
  unfold display Periodic.fallback
  simp only [displayOrCompact_budget slots budget next,congrFun same]

theorem display_stable (slots : Slots) (budget : Nat) (old : JSString)
    (ok : (display slots budget (some old)).map Subtype.val = some s) :
    s = old := by
  rcases display_iff.mp ok with pass | ⟨_,hit,_⟩
  · exact displayOrCompact_stable slots budget old pass
  · exact (Option.some.inj hit).symm

/-- Replaying an earlier successful result is always possible on the
same slots, even if the parser's optimization budget changes. -/
theorem display_reuse (found : (display slots budget).map Subtype.val = some s) :
    (display slots next (some s)).map Subtype.val = some s := by
  apply display_iff.mpr
  rcases display_iff.mp found with old | ⟨_,_,cert⟩
  · exact .inl (displayOrCompact_reuse slots budget next old)
  · cases eq : displayOrCompact slots next (some s) with
    | none => exact .inr ⟨rfl,rfl,cert⟩
    | some answer =>
      have uniq := displayOrCompact_stable slots next s (s := answer.val) (by rw [eq];rfl)
      exact .inl (congrArg some uniq)

end Ecma262.RegExp.Reader
