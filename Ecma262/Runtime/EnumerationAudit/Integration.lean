module

public import Ecma262.Runtime.EnumerationAudit.Abrupt

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Enumeration

variable {δ : Dispatch} {r : Realm} {h mid final : Heap} {f g : Frontier}
  {id : ObjectId} {c : Cell} {state : ForInIterator} {plan : Plan} {p : Policy}

/-- A result consists of all visible effects of the buffered answer,
followed by the real bookkeeping and iterator-result allocation. If an
internal method fails, there is neither a parked queue nor a reply. -/
def Buffered (r : Realm) (δ : Dispatch) (id : ObjectId) (h : Heap) (f : Frontier)
    (final : Heap) (out : Outcome Value) : Prop :=
  (∃ mid g result, Answer δ h f mid g result ∧ Runs δ mid (finishBuffered r id g result) final out)
    ∨ ∃ err, Interrupted δ h f final err ∧ out = .error err

theorem read_at (found : h.objects id = some c) {k : Cell → Program α} :
    Runs δ h (Program.bind (read id) k) final out ↔ Runs δ h (k c) final out := by
  constructor
  · intro run
    cases run with
    | step cmd tail =>
      obtain ⟨_,live,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      cases Option.some.inj (live.symm.trans found)
      exact tail
  · exact fun run => .step (.read found) run

theorem plan_at (found : h.objects id = some c) (active : c.forInIterator = some state) :
    Runs δ h (bufferedNext r (.object id) plan) final out ↔
      (∃ mid g result, Runs δ h (perform (resumeFrontier state) plan) mid (.ok (g,result)) ∧
        Runs δ mid (finishBuffered r id g result) final out) ∨
      ∃ err, Runs δ h (perform (resumeFrontier state) plan) final (.error err) ∧ out = .error err := by
  simp only [bufferedNext,Bind.bind,read_at found,EnvironmentRecords.required_iff,active,
    Option.some.injEq,exists_eq_left']
  rw [Conventions.question_iff]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨_,⟨_,_⟩,first,finish⟩
    exact ⟨_,_,_,first,finish⟩
  · rintro ⟨_,_,_,first,finish⟩
    exact ⟨_,_,first,finish⟩

/-- Every permitted buffered answer and every permitted abrupt prefix
can be realized by a finite choice. This is equality of heap-sensitive
relations, retaining the order of all calls into user code. -/
theorem buffered_iff (found : h.objects id = some c) (active : c.forInIterator = some state) :
    (∃ plan, Runs δ h (bufferedNext r (.object id) plan) final out) ↔
      Buffered r δ id h (resumeFrontier state) final out := by
  constructor
  · rintro ⟨plan,run⟩
    rcases (plan_at found active).mp run with ⟨_,_,_,step,finish⟩|⟨_,fail,rfl⟩
    · exact .inl ⟨_,_,_,perform_sound step,finish⟩
    · exact .inr ⟨_,perform_error fail,rfl⟩
  · rintro (⟨_,_,_,step,finish⟩|⟨_,fail,rfl⟩)
    · obtain ⟨plan,run⟩ := step.executable
      exact ⟨plan,(plan_at found active).mpr (.inl ⟨_,_,_,run,finish⟩)⟩
    · obtain ⟨plan,run⟩ := interrupted_iff.mp fail
      exact ⟨plan,(plan_at found active).mpr (.inr ⟨_,run,rfl⟩)⟩

theorem chosen (planned : p.plan = some plan) :
    next r (.object id) (some p) = bufferedNext r (.object id) plan := by
  simp only [next,planned]

def Immediate (r : Realm) (δ : Dispatch) (id : ObjectId) (h final : Heap)
    (out : Outcome Value) : Prop :=
  Runs δ h (forInNext r (.object id)) final out ∨
    ∃ p : Policy, p.plan = none ∧ Runs δ h (next r (.object id) (some p)) final out

theorem varying_iff (found : h.objects id = some c) (active : c.forInIterator = some state)
    (vary : h.enumerations id = some .varying) :
    Runs δ h (dispatch r (.object id)) final out ↔
      Immediate r δ id h final out ∨ Buffered r δ id h (resumeFrontier state) final out := by
  rw [dispatch_iff _ _ _ _ _ _ _ vary]
  constructor
  · rintro ⟨_|p,run⟩
    · exact .inl (.inl run)
    · cases choice : p.plan with
      | none => exact .inl (.inr ⟨p,choice,run⟩)
      | some plan =>
        exact .inr ((buffered_iff found active).mp ⟨plan,by rw [← chosen choice]; exact run⟩)
  · rintro ((run|⟨p,_,run⟩)|buffered)
    · exact ⟨none,run⟩
    · exact ⟨some p,run⟩
    · obtain ⟨plan,run⟩ := (buffered_iff found active).mpr buffered
      exact ⟨some {plan := some plan},run⟩

private theorem blocked {body : σ → Program (σ ⊕ α)} {start : σ}
    (missing : ∀ {last result}, ¬Runs δ h (body start) last result) :
    ¬Runs δ h (Program.repeatFrom start body) final out := by
  intro run
  cases Conventions.repeat_iff.mp run with
  | more first _ | stop first | abrupt first => exact missing first

theorem no_immediate (found : h.objects id = some c) (active : c.forInIterator = some (parked f)) :
    ¬Immediate r δ id h final out := by
  rintro (run|⟨p,immediate,run⟩)
  · simp only [forInNext] at run
    refine blocked (fun {_ _} first => ?_) run
    simp only [Bind.bind,read_at found,EnvironmentRecords.required_iff,active,Option.some.injEq,
      exists_eq_left'] at first
    exact EnvironmentRecords.no_required first
  · simp only [next,immediate] at run
    refine blocked (fun {_ _} first => ?_) run
    simp only [scheduledStep,Bind.bind,read_at found,EnvironmentRecords.required_iff,active,
      Option.some.injEq,exists_eq_left'] at first
    exact EnvironmentRecords.no_required first

/-- The implementation cannot forget a saved queue by reverting to
the reference path, a permutation, or a fresh snapshot. -/
theorem parked_iff (found : h.objects id = some c) (active : c.forInIterator = some (parked f))
    (vary : h.enumerations id = some .varying) :
    Runs δ h (dispatch r (.object id)) final out ↔ Buffered r δ id h f final out := by
  rw [varying_iff found active vary]
  exact or_iff_right (no_immediate found active)

end Ecma262.Runtime.Enumeration
