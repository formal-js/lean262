module

public import Ecma262.Runtime.Tail.Resources.Forwarding
public import Ecma262.Runtime.GeneratorAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Forwarding
open SimpleAudit (extend extend_suspension split_suspension)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- A captured program cannot end with an uncaught abrupt completion.
The delayed continuation after a loop has the same property, irrespective
of whether the loop body can itself throw. -/
private def closed (p : Program α) : Prop :=
  match p with
  | .endWith answer => ∃ x, answer = .ok x
  | .step _ k | .saveGenerator _ _ _ k | .startAsync _ _ _ k | .loop _ _ k =>
    ∀ answer, closed (k answer)

private theorem captured (p : Program α) : closed p.capture := by
  induction p with
  | endWith => exact ⟨_,rfl⟩
  | _ => assumption

private theorem through (p : Program α) (k : Outcome α → Program β) (ok : ∀ v, closed (k v)) :
    closed (Program.bind p.capture k) := by
  induction p with
  | endWith => exact ok _
  | _ => intro v; solve_by_elim

private theorem resume (p : Program (σ ⊕ β)) (body : σ → Program (σ ⊕ β))
    (k : Outcome β → Program α) (ok : ∀ v, closed (k v)) :
    closed (resumeLoop p body k) := by
  unfold resumeLoop
  apply through
  rintro (_|(_|_))
  · exact ok _
  · exact ok
  · exact ok _

variable {δ : Dispatch} {h f : Heap} {p : Program α} {pt : SuspensionPoint}

private theorem remains {k : Outcome Value → Program α} (pause : Suspends δ h p f pt k) :
    closed p → ∀ v, closed (k v) := by
  apply Suspends.rec (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ p _ _ k _ => closed p → ∀ v, closed (k v))
    (motive_4 := fun _ _ _ _ _ _ => True) (motive_5 := fun _ _ _ _ _ => True) (t := pause)
  all_goals intros
  all_goals try exact True.intro
  all_goals simp only [closed] at *
  all_goals first | apply resume; assumption | solve_by_elim

private theorem unwrap_capture (q : Program α) : Program.bind q.capture Program.endWith = q := by
  induction q with
  | endWith => rfl
  | _ => simp only [Program.bind,Program.capture, *]

private theorem handler {q : Program β} (ok : closed q) (f : β → Outcome α) :
    (Program.bind q (fun v => Program.endWith (f v))).capture =
      Program.bind q (fun v => .done (f v)) := by
  induction q with
  | endWith result =>
    obtain ⟨_,rfl⟩ := ok
    rfl
  | _ =>
    simp only [Program.bind,Program.capture]
    congr 1
    funext answer
    simp only [closed] at ok
    solve_by_elim

private theorem recapture {q : Program (Outcome α)} (ok : closed q) :
    (Program.bind q Program.endWith).capture = q :=
  (handler ok id).trans (JSON.LiteralEvaluation.bind_done q)

/-- Inversion for suspension beneath a completion handler. In particular
there is no spurious suspended continuation that swallows a later
generator return or throw. The loop case includes any number of iterations. -/
theorem capture_iff {k : Outcome Value → Program (Outcome α)} :
    Suspends δ h p.capture f pt k ↔ ∃ resume, Suspends δ h p f pt resume ∧
      k = fun answer => (resume answer).capture := by
  constructor
  · intro paused
    have raw := extend_suspension paused Program.endWith
    rw [unwrap_capture] at raw
    refine ⟨_,raw,?_⟩
    funext ans
    exact (recapture (remains paused (captured p) ans)).symm
  · rintro ⟨_,paused,rfl⟩
    exact ArrayFromAsync.pause_capture paused

end Ecma262.Runtime.Tail.Resources.Forwarding
