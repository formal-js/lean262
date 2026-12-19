module

public import Ecma262.CollectionOrder
public import Ecma262.Runtime.ZipAudit.Close

@[expose] public section

namespace Ecma262.Runtime.CollectionAbrupt
open Collections CollectionKeys CollectionKeys.Combine CollectionOrder

/-- Each transition is a successful non-terminal iteration, so the trace
never steps past either exhaustion or a terminal return. -/
inductive Prefix (move : Heap → σ → Heap → σ → Prop) : Heap → σ → Heap → σ → Prop
  | nil : Prefix move h s h s
  | more (step : move h s m t) (rest : Prefix move m t last u) :
    Prefix move h s last u

variable {δ : Dispatch} {h f : Heap} {e : Abrupt}

theorem bind_error {prog : Program α} {k : α → Program β} :
    Runs δ h (Program.bind prog k) f (.error e) ↔
      Runs δ h prog f (.error e) ∨
      ∃ m a, Runs δ h prog m (.ok a) ∧ Runs δ m (k a) f (.error e) := by
  rw [Conventions.question_iff]
  simp [or_comm]

theorem repeat_error {body : σ → Program (σ ⊕ α)} {s : σ}
    {move : Heap → σ → Heap → σ → Prop} {fail : Heap → σ → Heap → Abrupt → Prop}
    (normal : ∀ {h s m t}, Runs δ h (body s) m (.ok (.inl t)) ↔ move h s m t)
    (abrupt : ∀ {h s f e}, Runs δ h (body s) f (.error e) ↔ fail h s f e) :
    Runs δ h (Program.repeatFrom s body) f (.error e) ↔
      ∃ m t, Prefix move h s m t ∧ fail m t f e := by
  rw [Conventions.repeat_iff]
  constructor
  · intro run
    let motive := fun (h : Heap) (s : σ) (f : Heap) (out : Outcome α) =>
      ∀ e, out = .error e → ∃ m t, Prefix move h s m t ∧ fail m t f e
    have proof : motive h s f (.error e) := by
      refine EnvironmentRecords.iterate motive ?_ ?_ ?_ run
      · intro _ _ _ _ _ _ eq; contradiction
      · intro _ _ _ _ step _ eq; cases eq
        exact ⟨_,_,.nil,abrupt.mp step⟩
      · intro _ _ _ _ _ _ step ih err eq
        obtain ⟨_,_,hist,stop⟩ := ih err eq
        exact ⟨_,_,.more (normal.mp step) hist,stop⟩
    exact proof e rfl
  · rintro ⟨m,t,hist,stop⟩
    induction hist with
    | nil => exact .abrupt (abrupt.mpr stop)
    | more step _ ih => exact .more (normal.mpr step) (ih stop)

/-- The heap on the left is the *post-effect* heap of the failing
operation. Only a pending internal fault needs a fresh language identity.
The returned marker is included because Dispatch is arbitrary. -/
def Published (r : Realm) (m : Heap) (raw : Abrupt) (f : Heap) (out : Abrupt) : Prop :=
  match raw with
  | .fault err => ∃ id, m.objects id = none ∧
      f = m.set id (errorCell (r.errorProto (.native err))) ∧ out = .thrown (.object id)
  | _ => f = m ∧ out = raw

theorem expose_error {r : Realm} {prog : Program α} :
    Runs δ h (exposeThrow r prog) f (.error e) ↔
    ∃ m raw, Runs δ h prog m (.error raw) ∧ Published r m raw f e := by
  simp only [exposeThrow,Bind.bind]
  rw [ZipAudit.inspect_iff]
  constructor
  · rintro ⟨m,answer,run,rest⟩
    rcases answer with (_|kind|_)|v
    all_goals first | (cases rest; done) | skip
    all_goals refine ⟨_,_,run,?_⟩
    all_goals first | (cases rest; exact ⟨rfl,rfl⟩) | skip
    simp only [thrownValue,Bind.bind,Program.bind_assoc] at rest
    rcases Conventions.question_iff.mp rest with ⟨_,_,allocRun,tail⟩|⟨_,allocRun,_⟩
    all_goals
      change ReferenceRecords.run _ (alloc _) _ _ _ at allocRun
      rw [ReferenceRecords.run_alloc] at allocRun
      obtain ⟨id,fresh,rfl,eq⟩ := allocRun
      cases eq
    cases tail
    exact ⟨_,fresh,rfl,rfl⟩
  · rintro ⟨m,raw,run,pub⟩
    refine ⟨_,_,run,?_⟩
    cases raw with
    | fault err =>
      obtain ⟨id,fresh,rfl,rfl⟩ := pub
      exact .step (.alloc fresh) .done
    | _ => obtain ⟨rfl,rfl⟩ := pub; exact .done

end Ecma262.Runtime.CollectionAbrupt
