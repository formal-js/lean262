module

public import Ecma262.Runtime.JobCallback
public import Ecma262.Runtime.Conventions

@[expose] public section

namespace Ecma262.Runtime.JobCallback

variable {δ : Dispatch} {h h' : Heap}

theorem uncapture {p : Program α} {answer : Outcome (Outcome α)}
    (run : Runs δ h p.capture h' answer) :
    ∃ out, answer = .ok out ∧ Runs δ h p h' out := by
  induction p generalizing h with
  | endWith result => cases run; exact ⟨_,rfl,.done⟩
  | step cmd next ih =>
    cases run with
    | step effect rest =>
      obtain ⟨_,rfl,tail⟩ := ih _ rest
      exact ⟨_,rfl,.step effect tail⟩
  | saveGenerator g ctx task next _ ih =>
    cases run with
    | saveGenerator fresh rest =>
      obtain ⟨_,rfl,tail⟩ := ih _ rest
      exact ⟨_,rfl,.saveGenerator fresh tail⟩
  | startAsync ctx cap task next _ ih =>
    cases run with
    | startAsync start rest =>
      obtain ⟨_,rfl,tail⟩ := ih _ rest
      exact ⟨_,rfl,.startAsync start tail⟩
  | loop state body next _ ih =>
    cases run with
    | loop steps rest =>
      obtain ⟨_,rfl,tail⟩ := ih _ rest
      exact ⟨_,rfl,.loop steps tail⟩

/-- The arguments and callback passed to Call are the original ones,
and both the host's cleanup and the caller receive its exact completion.
The two host phases may perform effects of their own. -/
theorem browser_call :
    Runs δ h (hostCallJobCallback true cb recv args) h' out ↔
    ∃ start saved finish,
      Runs δ h (δ.host.enterJobCallback cb recv args) start (.ok saved) ∧
      Runs δ start (call (.object cb.callback) recv args) finish out ∧
      Runs δ finish (δ.host.leaveJobCallback cb recv args saved out) h' (.ok ()) := by
  constructor
  · intro run
    cases run with
    | step enter rest =>
      obtain ⟨saved,rfl,prepared⟩ := response enter
      change Runs δ _ (Program.bind (call (.object cb.callback) recv args).capture
        (fun result => Program.bind (Program.issue (.leaveJobCallback cb recv args saved result))
          (fun _ => .endWith result))) h' out at rest
      obtain ⟨_,_,action,cleanup⟩ := Conventions.steps_iff.mp rest
      obtain ⟨_,rfl,actual⟩ := uncapture action
      cases cleanup with
      | step leave tail =>
        obtain ⟨rfl,restored⟩ := response leave
        cases tail
        exact ⟨_,_,_,prepared,actual,restored⟩
  · rintro ⟨_,_,_,prepared,actual,restored⟩
    refine .step (.enterJobCallback prepared) ?_
    apply Runs.bind_normal actual.capture
    exact .step (.leaveJobCallback restored) .done

theorem unchanged_capture (standard : δ.host.makeJobCallback fn = .done none) :
    Runs δ h (hostMakeJobCallback browser fn) h' out ↔
      h' = h ∧ out = .ok {callback := fn} := by
  constructor
  · intro run
    cases browser with
    | false => cases run; exact ⟨rfl,rfl⟩
    | true =>
      obtain ⟨_,make,rfl⟩ := browser_make.mp run
      rw [standard] at make
      cases make
      exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact unchanged_make browser fn standard

/-- Default host fields still give precisely Call in a browser. -/
theorem unchanged_call
    (enter : δ.host.enterJobCallback cb recv args = .done none)
    (leave : ∀ out, δ.host.leaveJobCallback cb recv args none out = .done ()) :
    Runs δ h (hostCallJobCallback browser cb recv args) h' out ↔
      Runs δ h (call (.object cb.callback) recv args) h' out := by
  cases browser with
  | false => exact Iff.rfl
  | true =>
    rw [browser_call]
    constructor
    · rintro ⟨start,saved,finish,prepared,actual,restored⟩
      rw [enter] at prepared
      cases prepared
      rw [leave] at restored
      cases restored
      exact actual
    · intro actual
      exact ⟨_,none,_,by rw [enter]; exact .done,actual,by rw [leave]; exact .done⟩

end Ecma262.Runtime.JobCallback
