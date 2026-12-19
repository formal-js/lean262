module

public import Ecma262.Runtime.Enumeration
public import Ecma262.Runtime.EnvironmentRecords.Effects
public import Ecma262.Runtime.Conventions

@[expose] public section

namespace Ecma262.Runtime.Enumeration

variable {δ : Dispatch} {h mid final : Heap} {f g : Frontier} {p : Program α}
    {k : α → Program β}

theorem checked_iff {test : Prop} [Decidable test] :
    Runs δ h (checked test p) final out ↔ test ∧ Runs δ h p final out := by
  unfold checked
  split
  · rename_i yes; simp only [yes,true_and]
  · rename_i no
    simp only [no,false_and]
    exact iff_false_intro EnvironmentRecords.no_required

theorem bind_ok :
    Runs δ h (Program.bind p k) final (.ok y) ↔
      ∃ mid x, Runs δ h p mid (.ok x) ∧ Runs δ mid (k x) final (.ok y) := by
  simp [Conventions.question_iff]

theorem done_ok :
    Runs δ h (.done x) final (.ok y) ↔ final = h ∧ y = x := by
  constructor
  · intro run; cases run; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .done

theorem act_sound {action : Action} (run : Runs δ h (act f action) final (.ok g)) :
    Process δ h f final g := by
  cases action with
  | ownKeys =>
    simp only [act,Bind.bind,pure,checked_iff,EnvironmentRecords.required_iff] at run
    simp only [bind_ok,done_ok] at run
    obtain ⟨obj,atObj,initial,_,keys,get,rfl,rfl⟩ := run
    exact .ownKeys atObj initial get
  | refresh extra =>
    simp only [act,Bind.bind,pure,EnvironmentRecords.required_iff] at run
    simp only [bind_ok,checked_iff,done_ok] at run
    obtain ⟨obj,atObj,pending,seen,_,keys,get,⟨unique,novel⟩,rfl,rfl⟩ := run
    exact .refresh atObj seen get unique novel
  | take left name right =>
    simp only [act,Bind.bind,pure,checked_iff] at run
    obtain ⟨pending,run⟩ := run
    split at run
    · rename_i seen
      obtain ⟨rfl,rfl⟩ := done_ok.mp run
      exact .shadowed pending seen
    · rename_i fresh
      simp only [EnvironmentRecords.required_iff] at run
      simp only [bind_ok,done_ok] at run
      obtain ⟨obj,atObj,_,desc,get,rfl,rfl⟩ := run
      exact .descriptor atObj pending fresh get
  | parent =>
    simp only [act,Bind.bind,pure,checked_iff,EnvironmentRecords.required_iff] at run
    simp only [bind_ok,done_ok] at run
    obtain ⟨obj,atObj,empty,_,proto,get,rfl,rfl⟩ := run
    exact .parent atObj empty get

theorem Process.executable (step : Process δ h f final g) :
    ∃ action, Runs δ h (act f action) final (.ok g) := by
  cases step with
  | ownKeys atObj initial get =>
    refine ⟨.ownKeys,?_⟩
    simp only [act,Bind.bind,pure,checked_iff,EnvironmentRecords.required_iff]
    simp only [bind_ok,done_ok]
    exact ⟨_,atObj,initial,_,_,get,rfl,rfl⟩
  | @refresh _ _ _ _ _ additions _ atObj seen get unique novel =>
    refine ⟨.refresh additions,?_⟩
    simp only [act,Bind.bind,pure,EnvironmentRecords.required_iff]
    simp only [bind_ok,checked_iff,done_ok]
    exact ⟨_,atObj,_,seen,_,_,get,⟨unique,novel⟩,rfl,rfl⟩
  | @shadowed left name right _ _ pending seen =>
    refine ⟨.take left name right,?_⟩
    simp only [act,checked_iff]
    refine ⟨pending,?_⟩
    simp only [seen,ite_true]; exact .done
  | @descriptor _ left name right _ _ _ _ atObj pending fresh get =>
    refine ⟨.take left name right,?_⟩
    simp only [act,checked_iff]
    refine ⟨pending,?_⟩
    simp only [fresh,ite_false]
    simp only [Bind.bind,pure,EnvironmentRecords.required_iff]
    simp only [bind_ok,done_ok]
    exact ⟨_,atObj,_,_,get,rfl,rfl⟩
  | parent atObj empty get =>
    refine ⟨.parent,?_⟩
    simp only [act,Bind.bind,pure,checked_iff,EnvironmentRecords.required_iff]
    simp only [bind_ok,done_ok]
    exact ⟨_,atObj,empty,_,_,get,rfl,rfl⟩

theorem perform_sound {plan : Plan} (run : Runs δ h (perform f plan) final (.ok (g,result))) :
    Answer δ h f final g result := by
  induction plan generalizing h f with
  | more action tail ih =>
    simp only [perform,Bind.bind,bind_ok] at run
    obtain ⟨_,_,step,later⟩ := run
    exact .more (act_sound step) (ih later)
  | emit left name right =>
    simp only [perform,checked_iff,pure,done_ok,Prod.mk.injEq] at run
    obtain ⟨ready,rfl,rfl,rfl⟩ := run
    exact .emit ready
  | done =>
    simp only [perform,checked_iff,pure,done_ok,Prod.mk.injEq] at run
    obtain ⟨⟨atEnd,exhausted,empty⟩,rfl,rfl,rfl⟩ := run
    exact .done atEnd exhausted empty

theorem Answer.executable (answer : Answer δ h f final g result) :
    ∃ plan, Runs δ h (perform f plan) final (.ok (g,result)) := by
  induction answer with
  | more step _ ih =>
    obtain ⟨action,first⟩ := step.executable
    obtain ⟨tail,later⟩ := ih
    exact ⟨.more action tail,first.bind_normal later⟩
  | @emit left name right _ _ ready =>
    refine ⟨.emit left name right,?_⟩
    simp only [perform,checked_iff]
    exact ⟨ready,.done⟩
  | done atEnd exhausted empty =>
    exact ⟨.done,checked_iff.mpr ⟨⟨atEnd,exhausted,empty⟩,.done⟩⟩

theorem answer_iff :
    Answer δ h f final g result ↔
      ∃ plan, Runs δ h (perform f plan) final (.ok (g,result)) :=
  ⟨Answer.executable,fun ⟨_,run⟩ => perform_sound run⟩

end Ecma262.Runtime.Enumeration
