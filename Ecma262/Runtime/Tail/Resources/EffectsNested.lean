module

public import Ecma262.Runtime.Tail.Resources.EffectsLoop

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Effects.Family

set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

variable {σ β α : Type} {m : Family σ β α} {δ : Dispatch} {h f : Heap}
  {out : Outcome α} {x y : σ} {e : Abrupt} {v : α}

theorem stage_stop :
    Runs δ h (m.stage x) f (.ok (.inr v)) ↔ Runs δ h (m.body x) f (.ok (.inr v)) := by
  rw [stage,Conventions.question_iff]
  constructor
  · rintro (⟨mid,req,body,tail⟩|⟨_,_,bad⟩)
    · cases req with
      | inr => cases tail; exact body
      | inl =>
        simp only [dispatch,Bind.bind,Conventions.question_iff] at tail
        rcases tail with ⟨_,_,_,⟨_,_,_,done⟩|⟨_,_,bad⟩⟩|⟨_,_,bad⟩
        · cases done
        · contradiction
        · contradiction
    · contradiction
  · exact fun body => .inl ⟨_,_,body,.done⟩

/-- A failure during selection has released the caller. A failure while
computing the request (for example in argument evaluation) has not. -/
theorem stage_error :
    Runs δ h (m.stage x) f (.error e) ↔ Runs δ h (m.body x) f (.error e) ∨
      ∃ before request, Runs δ h (m.body x) before (.ok (.inl request)) ∧
        Runs δ (released before) (m.select request) f (.error e) := by
  rw [stage,Conventions.question_iff]
  constructor
  · rintro (⟨mid,req,body,tail⟩|⟨_,bad,eq⟩)
    · cases req with
      | inr => cases tail
      | inl req =>
        simp only [dispatch,Bind.bind,Conventions.question_iff,release_iff] at tail
        rcases tail with ⟨_,_,⟨rfl,_⟩,⟨_,_,_,done⟩|⟨_,err,eq⟩⟩|⟨_,⟨_,bad⟩,_⟩
        · cases done
        · cases eq; exact .inr ⟨_,_,body,err⟩
        · contradiction
    · cases eq; exact .inl bad
  · rintro (bad|⟨mid,req,body,err⟩)
    · exact .inr ⟨_,bad,rfl⟩
    · refine .inl ⟨mid,_,body,?_⟩
      simp only [dispatch,Bind.bind,Conventions.question_iff,release_iff]
      exact .inl ⟨_,(),⟨rfl,trivial⟩,.inr ⟨_,err,rfl⟩⟩

/-- One source-level nesting of the existing withContext operation.
Only the successfully selected next state invokes the continuation. -/
def layer (m : Family σ β α) (x : σ) (next : σ → Program α) : Program α :=
  withContext (m.frame x) (Program.bind (m.stage x) fun
    | .inr v => .done v
    | .inl y => next y)

/-- Unfold the loop into a real nested activation. Replacing all logical
pushes with compact pushes changes neither the final heap nor the completion. -/
private theorem growing :
    Runs δ h (m.execute .growing x) f out ↔
    Runs δ h (m.layer x (m.execute .growing)) f out := by
  rw [execute,GlobalAudit.restored,layer,GlobalAudit.restored]
  constructor
  · rintro ⟨mid,loop,rfl⟩
    cases Conventions.repeat_iff.mp loop with
    | stop work =>
      exact ⟨_,Conventions.question_iff.mpr (.inl ⟨_,_,stop.mp work,.done⟩),rfl⟩
    | abrupt work =>
      exact ⟨_,Conventions.question_iff.mpr (.inr ⟨_,abrupt.mp work,rfl⟩),rfl⟩
    | more work rest =>
      obtain ⟨before,stage,rfl⟩ := transfer.mp work
      refine ⟨{mid with contexts := before.contexts},Conventions.question_iff.mpr (.inl ⟨_,_,stage,?_⟩),rfl⟩
      exact GlobalAudit.restored.mpr ⟨_,Conventions.repeat_iff.mpr rest,rfl⟩
  · rintro ⟨mid,work,rfl⟩
    rcases Conventions.question_iff.mp work with ⟨before,next,stage,tail⟩|⟨_,bad,rfl⟩
    · cases next with
      | inr => cases tail; exact ⟨_,Conventions.repeat_iff.mpr (.stop (stop.mpr stage)),rfl⟩
      | inl =>
        obtain ⟨last,loop,rfl⟩ := GlobalAudit.restored.mp tail
        exact ⟨last,Conventions.repeat_iff.mpr
          (.more (transfer.mpr ⟨_,stage,rfl⟩) (Conventions.repeat_iff.mp loop)),rfl⟩
    · exact ⟨_,Conventions.repeat_iff.mpr (.abrupt (abrupt.mpr bad)),rfl⟩

theorem nested (ok : m.Compatible) :
    Runs δ h (m.execute .bounded x) f out ↔
      Runs δ h (m.layer x (m.execute .bounded)) f out := by
  rw [equivalent ok .bounded .growing,growing]
  unfold layer
  rw [GlobalAudit.restored,GlobalAudit.restored]
  apply exists_congr
  intro mid
  apply and_congr_left
  intro _
  rw [Conventions.question_iff,Conventions.question_iff]
  apply or_congr_left
  apply exists_congr
  intro before
  apply exists_congr
  intro next
  apply and_congr_right
  intro _
  cases next
  · exact equivalent ok .growing .bounded
  · exact Iff.rfl

/-- Reachable entry boundaries in the compact loop. No precomputed list
of states or depth bound is assumed. -/
inductive Entry (δ : Dispatch) (m : Family σ β α) (initial : Heap) (first : σ) :
    Nat → Heap → σ → Prop
  | start : Entry δ m initial first 0
      {initial with contexts := m.frame first :: initial.contexts} first
  | next {x y : σ} (prior : Entry δ m initial first n before x)
      (step : Runs δ before (m.step .bounded x) after (.ok (.inl y))) :
      Entry δ m initial first (n + 1) after y

theorem Entry.bound {n : Nat} {initial : Heap} {first : σ}
    (occurs : Entry δ m initial first n h x) :
    h.contexts.head? = some (m.frame x) ∧
    h.contexts.length ≤ (if n = 0 then initial.contexts.length + 1 else 2) := by
  cases occurs with
  | start => exact ⟨rfl,Nat.le_refl _⟩
  | next _ step => exact Family.bound step

end Ecma262.Runtime.Tail.Resources.Effects.Family
