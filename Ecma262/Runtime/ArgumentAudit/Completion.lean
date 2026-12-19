module

public import Ecma262.Runtime.ReferenceRecords.Calls

@[expose] public section

namespace Ecma262.Runtime.ArgumentAudit
open ReferenceRecords

/-- Completion records both normal and abrupt outcomes. Inspection of
the record runs on the heap left by the captured computation. -/
def inspect (p : Effect α) (k : Outcome α → Effect β) : Effect β :=
  fun h final out => ∃ mid result, p h mid result ∧ k result mid final out

variable {δ : Dispatch} {h final : Heap}

theorem captured {p : Program α} (proof : Runs δ h p.capture final report) :
    ∃ result, report = .ok result ∧ Runs δ h p final result := by
  induction p generalizing h with
  | endWith result => cases proof; exact ⟨_,rfl,.done⟩
  | step cmd next ih =>
    cases proof with
    | step issued tail =>
      obtain ⟨_,rfl,last⟩ := ih _ tail
      exact ⟨_,rfl,.step issued last⟩
  | loop initial body next _ ih =>
    cases proof with
    | loop reps tail =>
      obtain ⟨_,rfl,last⟩ := ih _ tail
      exact ⟨_,rfl,.loop reps last⟩
  | startAsync ctx cap task next _ ih =>
    cases proof with
    | startAsync start tail =>
      obtain ⟨_,rfl,last⟩ := ih _ tail
      exact ⟨_,rfl,.startAsync start last⟩
  | saveGenerator generator ctx task next _ ih =>
    cases proof with
    | saveGenerator save tail =>
      obtain ⟨_,rfl,last⟩ := ih _ tail
      exact ⟨_,rfl,.saveGenerator save last⟩

theorem run_inspect (p : Program α) (k : Outcome α → Program β) :
    run δ (Program.bind p.capture k) = inspect (run δ p) (fun answer => run δ (k answer)) := by
  funext h final out
  apply propext
  constructor
  · intro proof
    rcases Conventions.question_iff.mp proof with ⟨_,_,first,last⟩ | ⟨_,bad,_⟩
    · obtain ⟨_,eq,run⟩ := captured first
      cases eq; exact ⟨_,_,run,last⟩
    · obtain ⟨_,eq,_⟩ := captured bad; contradiction
  · rintro ⟨_,_,first,last⟩
    exact Runs.bind_normal (Runs.capture first) last

theorem inspect_success (value : α) (k : Outcome α → Effect β) :
    inspect (success value) k = k (.ok value) := by
  funext h final out
  apply propext
  exact ⟨fun ⟨_,_,⟨rfl,rfl⟩,proof⟩ => proof,fun proof => ⟨_,_,⟨rfl,rfl⟩,proof⟩⟩

theorem inspect_failure (error : Fault) (k : Outcome α → Effect β) :
    inspect (ReferenceRecords.failure error) k = k (.error (.fault error)) := by
  funext h final out
  apply propext
  exact ⟨fun ⟨_,_,⟨rfl,rfl⟩,proof⟩ => proof,fun proof => ⟨_,_,⟨rfl,rfl⟩,proof⟩⟩

theorem inspect_followed (first : Effect α) (next : α → Effect β)
    (k : Outcome β → Effect γ) :
    inspect (followed first next) k = inspect first fun
      | .ok x => inspect (next x) k
      | .error err => k (.error err) := by
  funext h final out
  apply propext
  constructor
  · rintro ⟨_,_,(⟨_,_,run,more⟩ | ⟨_,bad,rfl⟩),rest⟩
    · exact ⟨_,_,run,_,_,more,rest⟩
    · exact ⟨_,_,bad,rest⟩
  · rintro ⟨_,result,first,last⟩
    cases result with
    | ok x =>
      obtain ⟨_,_,next,rest⟩ := last
      exact ⟨_,_,.inl ⟨_,_,first,next⟩,rest⟩
    | error err => exact ⟨_,_,.inr ⟨_,first,rfl⟩,last⟩

theorem followed_inspect (p : Effect α) (save : Outcome α → β) (k : β → Effect γ) :
    followed (inspect p (fun out => success (save out))) k =
      inspect p (fun out => k (save out)) := by
  funext h final out
  apply propext
  constructor
  · rintro (⟨_,_,⟨_,_,run,rfl,eq⟩,next⟩|⟨_,⟨_,_,_,_,bad⟩,_⟩)
    · cases eq; exact ⟨_,_,run,next⟩
    · contradiction
  · rintro ⟨_,_,run,next⟩
    exact .inl ⟨_,_,⟨_,_,run,rfl,rfl⟩,next⟩

theorem inspect_end (p : Effect α) :
    inspect p (fun answer => run δ (.endWith answer)) = p := by
  funext h final out
  apply propext
  constructor
  · rintro ⟨_,_,run,last⟩
    cases last
    exact run
  · exact fun proof => ⟨_,_,proof,.done⟩

end Ecma262.Runtime.ArgumentAudit
