module

public import Ecma262.Runtime.EnumerationAudit.Correspondence

@[expose] public section

namespace Ecma262.Runtime.Enumeration

/-- A failed internal method is the only source of an abrupt completion.
The proposal contains no implementation-supplied JavaScript outcome.
A refresh can fail before returning any list of keys. -/
inductive MethodFailure (δ : Dispatch) : Heap → Frontier → Heap → Abrupt → Prop
  | keys (atObject : f.current = some obj)
      (failed : Runs δ h (invoke obj .ownKeys) final (.error err)) :
      MethodFailure δ h f final err
  | descriptor (atObject : f.current = some obj)
      (pending : f.unprocessed = some (left ++ name :: right)) (fresh : name ∉ f.visited)
      (failed : Runs δ h (invoke obj (.own (.str name))) final (.error err)) :
      MethodFailure δ h f final err
  | parent (atObject : f.current = some obj) (empty : f.unprocessed = some [])
      (failed : Runs δ h (invoke obj .getProto) final (.error err)) :
      MethodFailure δ h f final err

inductive Interrupted (δ : Dispatch) : Heap → Frontier → Heap → Abrupt → Prop
  | failed (step : MethodFailure δ h f final err) : Interrupted δ h f final err
  | more (step : Process δ h f mid g) (later : Interrupted δ mid g final err) :
      Interrupted δ h f final err

variable {δ : Dispatch} {h final : Heap} {f : Frontier} {p : Program α}
    {k : α → Program β}

theorem bind_error :
    Runs δ h (Program.bind p k) final (.error err) ↔
      Runs δ h p final (.error err) ∨
        ∃ mid x, Runs δ h p mid (.ok x) ∧ Runs δ mid (k x) final (.error err) := by
  simp [Conventions.question_iff,or_comm]

theorem not_done : ¬ Runs δ h (.done x) final (.error err) := by intro run; cases run

theorem act_error {action : Action} (run : Runs δ h (act f action) final (.error err)) :
    MethodFailure δ h f final err := by
  cases action with
  | ownKeys =>
    simp only [act,Bind.bind,pure,checked_iff,EnvironmentRecords.required_iff] at run
    obtain ⟨obj,atObj,_,fail⟩ := run
    rcases bind_error.mp fail with get|⟨_,_,_,bad⟩
    · exact .keys atObj get
    · exact False.elim (not_done bad)
  | refresh additions =>
    simp only [act,Bind.bind,pure,EnvironmentRecords.required_iff] at run
    obtain ⟨obj,atObj,_,_,fail⟩ := run
    rcases bind_error.mp fail with get|⟨_,_,_,bad⟩
    · exact .keys atObj get
    · exact False.elim (not_done (checked_iff.mp bad).2)
  | take left name right =>
    simp only [act,Bind.bind,pure,checked_iff] at run
    obtain ⟨pending,run⟩ := run
    split at run
    · exact False.elim (not_done run)
    · rename_i fresh
      obtain ⟨obj,atObj,fail⟩ := EnvironmentRecords.required_iff.mp run
      rcases bind_error.mp fail with get|⟨_,_,_,bad⟩
      · exact .descriptor atObj pending fresh get
      · exact False.elim (not_done bad)
  | parent =>
    simp only [act,Bind.bind,pure,checked_iff,EnvironmentRecords.required_iff] at run
    obtain ⟨obj,atObj,empty,fail⟩ := run
    rcases bind_error.mp fail with get|⟨_,_,_,bad⟩
    · exact .parent atObj empty get
    · exact False.elim (not_done bad)

theorem MethodFailure.executable (step : MethodFailure δ h f final err) :
    ∃ action, Runs δ h (act f action) final (.error err) := by
  cases step with
  | keys atObj failed =>
    cases phase : f.unprocessed with
    | none =>
      refine ⟨.ownKeys,?_⟩
      simp only [act,Bind.bind,checked_iff,EnvironmentRecords.required_iff]
      exact ⟨_,atObj,phase,failed.bind_abrupt⟩
    | some pending =>
      refine ⟨.refresh [],?_⟩
      simp only [act,Bind.bind,EnvironmentRecords.required_iff]
      exact ⟨_,atObj,_,phase,failed.bind_abrupt⟩
  | @descriptor _ left name right _ _ _ _ atObj pending fresh failed =>
    refine ⟨.take left name right,?_⟩
    simp only [act,Bind.bind,checked_iff,fresh,ite_false,EnvironmentRecords.required_iff]
    exact ⟨pending,_,atObj,failed.bind_abrupt⟩
  | parent atObj empty failed =>
    refine ⟨.parent,?_⟩
    simp only [act,Bind.bind,checked_iff,EnvironmentRecords.required_iff]
    exact ⟨_,atObj,empty,failed.bind_abrupt⟩

theorem perform_error {plan : Plan} (run : Runs δ h (perform f plan) final (.error err)) :
    Interrupted δ h f final err := by
  induction plan generalizing h f with
  | more action tail ih =>
    simp only [perform,Bind.bind,bind_error] at run
    rcases run with fail|⟨_,_,step,later⟩
    · exact .failed (act_error fail)
    · exact .more (act_sound step) (ih later)
  | emit | done =>
    simp only [perform,checked_iff,pure] at run
    exact False.elim (not_done run.2)

theorem interrupted_iff :
    Interrupted δ h f final err ↔
      ∃ plan, Runs δ h (perform f plan) final (.error err) := by
  constructor
  · intro fail
    induction fail with
    | failed step =>
      obtain ⟨action,bad⟩ := step.executable
      exact ⟨.more action .done,bad.bind_abrupt⟩
    | more step _ ih =>
      obtain ⟨action,first⟩ := step.executable
      obtain ⟨tail,last⟩ := ih
      exact ⟨.more action tail,first.bind_normal last⟩
  · exact fun ⟨_,run⟩ => perform_error run

end Ecma262.Runtime.Enumeration
