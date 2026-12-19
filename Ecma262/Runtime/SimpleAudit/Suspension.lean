module

public import Ecma262.Runtime.Interfaces
public import Ecma262.Runtime.ReferenceRecords.Calls

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SimpleAudit

section
variable {δ : Dispatch} {h mid final : Heap} {p : Program α} {k : α → Program β}
    {point : SuspensionPoint} {resume : Outcome Value → Program β}

theorem before (first : Runs δ h p mid (.ok x)) (rest : Suspends δ mid (k x) final point resume) :
    Suspends δ h (Program.bind p k) final point resume := by
  induction p generalizing h with
  | endWith _ => cases first; exact rest
  | step _ _ ih => cases first with
    | step cmd tail => exact .step cmd (ih _ tail rest)
  | saveGenerator _ _ _ _ _ ih => cases first with
    | saveGenerator fresh tail => exact .saveGenerator fresh (ih _ tail rest)
  | startAsync _ _ _ _ _ ih => cases first with
    | startAsync start tail => exact .nested start (ih _ tail rest)
  | loop _ _ _ _ ih => cases first with
    | loop steps tail => exact .afterLoop steps (ih _ tail rest)

def extend (k : α → Program β) (next : Outcome Value → Program α) :=
  fun answer => Program.bind (next answer) k

private theorem extend_loop (body : σ → Program (σ ⊕ γ))
    (part : Outcome Value → Program (σ ⊕ γ)) (next : Outcome γ → Program α)
    (k : α → Program β) :
    extend k (fun v => resumeLoop (part v) body next) =
    (fun v => resumeLoop (part v) body (fun x => Program.bind (next x) k)) := by
  funext v
  simp only [extend,resumeLoop,Bind.bind,Program.bind_assoc]
  congr 1
  funext x
  rcases x with _|(_|_) <;> rfl

end
variable {δ : Dispatch}
private inductive PauseLoop (δ : Dispatch) (body : σ → Program (σ ⊕ γ)) (next : Outcome γ → Program α) :
    Heap → σ → Heap → SuspensionPoint → (Outcome Value → Program α) → Prop
  | after (steps : Repeats δ h s body mid result)
      (tail : Suspends δ mid (next result) final point resume) :
      PauseLoop δ body next h s final point resume
  | now (part : Suspends δ h (body s) final point resume) :
      PauseLoop δ body next h s final point (fun answer => resumeLoop (resume answer) body next)
  | more (part : Runs δ h (body s) mid (.ok (.inl s')))
      (tail : PauseLoop δ body next mid s' final point resume) :
      PauseLoop δ body next h s final point resume

private def extract (δ : Dispatch) : {α : Type} → Heap → Program α → Heap → SuspensionPoint →
    (Outcome Value → Program α) → Prop
  | _, h, .loop s body next, final, point, resume => PauseLoop δ body next h s final point resume
  | _, _, _, _, _, _ => True

private theorem extract_pauses {p : Program α} (paused : Suspends δ h p final point resume) :
    extract δ h p final point resume := by
  apply Suspends.rec (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun h p f pt k _ => extract δ h p f pt k)
    (motive_4 := fun _ _ _ _ _ _ => True) (motive_5 := fun _ _ _ _ _ => True) (t := paused)
  all_goals intros
  all_goals try exact True.intro
  · exact PauseLoop.after (by assumption) (by assumption)
  · exact PauseLoop.now (by assumption)
  · exact PauseLoop.more (by assumption) (by assumption)

variable {h mid final : Heap} {p : Program α} {k : α → Program β}
    {point : SuspensionPoint} {resume : Outcome Value → Program β}

/-- Inside a loop a suspended body retains its resumable position
and the continuation pending after the loop. -/
theorem extend_suspension {next : Outcome Value → Program α}
    (paused : Suspends δ h p final point next) (k : α → Program β) :
    Suspends δ h (Program.bind p k) final point (extend k next) := by
  induction p generalizing h final point with
  | endWith => cases paused
  | step cmd cont ih => cases paused with
    | here => exact .here
    | yielded => exact .yielded
    | step cmd tail => exact .step cmd (ih _ tail k)
  | saveGenerator _ _ _ _ _ ih => cases paused with
    | saveGenerator fresh tail => exact .saveGenerator fresh (ih _ tail k)
  | startAsync _ _ _ _ _ ih => cases paused with
    | nested start tail => exact .nested start (ih _ tail k)
  | loop s body cont _ ih =>
    have pp : PauseLoop δ body cont h s final point next := extract_pauses paused
    clear paused
    induction pp with
    | after steps tail => exact .afterLoop steps (ih _ tail k)
    | now part => rw [extend_loop]; exact .inLoop part
    | more part _ tail => exact .nextIteration part tail

/-- A suspension in a sequential computation is either in the first
operation with a saved continuation, or after a normal completion.
This includes suspension after arbitrarily many loop iterations. -/
theorem split_suspension (paused : Suspends δ h (Program.bind p k) final point resume) :
    (∃ next, Suspends δ h p final point next ∧ resume = extend k next) ∨
    (∃ mid x, Runs δ h p mid (.ok x) ∧ Suspends δ mid (k x) final point resume) := by
  induction p generalizing h final point resume with
  | endWith result =>
    cases result with
    | ok v => exact .inr ⟨_,v,.done,paused⟩
    | error e => cases paused
  | step cmd next ih =>
    cases paused with
    | here => exact .inl ⟨_,.here,rfl⟩
    | yielded => exact .inl ⟨_,.yielded,rfl⟩
    | step act tail =>
      rcases ih _ tail with ⟨_,sleep,eq⟩|⟨_,_,run,sleep⟩
      · exact .inl ⟨_,.step act sleep,eq⟩
      · exact .inr ⟨_,_,.step act run,sleep⟩
  | startAsync ctx cap task next _ ih =>
    cases paused with
    | nested start tail =>
      rcases ih _ tail with ⟨_,sleep,eq⟩|⟨_,_,run,sleep⟩
      · exact .inl ⟨_,.nested start sleep,eq⟩
      · exact .inr ⟨_,_,.startAsync start run,sleep⟩
  | saveGenerator g ctx task next _ ih =>
    cases paused with
    | saveGenerator fresh tail =>
      rcases ih _ tail with ⟨_,sleep,eq⟩|⟨_,_,run,sleep⟩
      · exact .inl ⟨_,.saveGenerator fresh sleep,eq⟩
      · exact .inr ⟨_,_,.saveGenerator fresh run,sleep⟩
  | loop state body next _ ih =>
    have pp : PauseLoop δ body (fun x => Program.bind (next x) k)
        h state final point resume := extract_pauses paused
    clear paused
    induction pp with
    | after steps tail =>
      rcases ih _ tail with ⟨_,sleep,eq⟩|⟨_,_,run,sleep⟩
      · exact .inl ⟨_,.afterLoop steps sleep,eq⟩
      · exact .inr ⟨_,_,.loop steps run,sleep⟩
    | now part => exact .inl ⟨_,.inLoop part,(extend_loop ..).symm⟩
    | more step _ tail =>
      rcases tail with
        ⟨_,sleep,eq⟩|⟨_,_,run,sleep⟩
      · exact .inl ⟨_,.nextIteration step sleep,eq⟩
      · cases run with
        | loop steps last => exact .inr ⟨_,_,.loop (.more step steps) last,sleep⟩


theorem suspension_iff :
    Suspends δ h (Program.bind p k) final point resume ↔
    (∃ next, Suspends δ h p final point next ∧ resume = extend k next) ∨
    (∃ mid x, Runs δ h p mid (.ok x) ∧ Suspends δ mid (k x) final point resume) := by
  refine ⟨split_suspension,?_⟩
  rintro (⟨_,sleep,rfl⟩|⟨_,_,run,sleep⟩)
  · exact extend_suspension sleep _
  · exact before run sleep

end Ecma262.Runtime.SimpleAudit
