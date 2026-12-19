module

public import Ecma262.Runtime.Tail.Resources.EffectsReplay

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Effects

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- A tail entry can finish, throw, or compute a request for another
entry. The second program selects its callee after PrepareForTailCall.
Both stages may perform effects. The request and state types can carry
values, identities and argument lists computed at run time. -/
structure Family (σ β α : Type) where
  frame : σ → ExecutionContext
  body : σ → Program (β ⊕ α)
  select : β → Program σ

namespace Family
variable {σ β α : Type} (m : Family σ β α)

/-- The check and argument processing in body precede release. On a
normal return there is no release or dispatch. -/
def dispatch : β ⊕ α → Program (σ ⊕ α)
  | .inr v => .done (.inr v)
  | .inl request => do
    prepareForTailCall
    return .inl (← m.select request)

def stage (x : σ) := Program.bind (m.body x) m.dispatch

def advance (mode : Mode) : σ ⊕ α → Program (σ ⊕ α)
  | .inr v => .done (.inr v)
  | .inl y => do
    push mode (m.frame y)
    return .inl y

def step (mode : Mode) (x : σ) := Program.bind (m.stage x) (m.advance mode)

/-- Normal return and abrupt exit both restore the caller that was
suspended on entry to the family. There is no limit on the number of
tail transfers. -/
def execute (mode : Mode) (x : σ) :=
  withContext (m.frame x) (Program.repeatFrom x (m.step mode))

/-- Proof obligations for individual stages, independent of which
representation is used for entry into a tail callee. -/
structure Compatible : Prop where
  active : ∀ x, Replays (m.body x) (m.body x)
  released : ∀ req, Replays (m.select req) (m.select req)

theorem compatible (active : ∀ x, Stable (m.body x)) (select : ∀ req, Stable (m.select req)) :
    m.Compatible :=
  ⟨fun x => .stable (active x),fun req => .stable (select req)⟩

variable {m} {δ : Dispatch} {h f : Heap} {out : Outcome α} {x y : σ} {mode : Mode}

theorem Compatible.replay (ok : m.Compatible) (a b : Mode) (x : σ) :
    Replays (m.step a x) (m.step b x) := by
  unfold step stage
  apply Replays.bind
  · apply Replays.bind (ok.active x)
    rintro (request|v)
    · simp only [dispatch,Bind.bind]
      apply Replays.bind Replays.prepare
      intro _
      apply Replays.bind (ok.released request)
      intro next
      exact .stable (.done _)
    · exact .stable (.done _)
  · rintro (next|v)
    · simp only [advance,Bind.bind]
      apply Replays.bind (Replays.push a b (m.frame next))
      intro _
      exact .stable (.done _)
    · exact .stable (.done _)

theorem equivalent (ok : m.Compatible) (a b : Mode) :
    Runs δ h (m.execute a x) f out ↔ Runs δ h (m.execute b x) f out :=
  ⟨(Replays.loop (ok.replay a b) x).enter _, (Replays.loop (ok.replay b a) x).enter _⟩

theorem transfer :
    Runs δ h (m.step mode x) f (.ok (.inl y)) ↔
      ∃ before, Runs δ h (m.stage x) before (.ok (.inl y)) ∧
        f = pushed mode (m.frame y) before := by
  rw [step,Conventions.question_iff]
  constructor
  · rintro (⟨mid,next,stage,add⟩|⟨_,_,bad⟩)
    · cases next with
      | inr => cases add
      | inl next =>
        rcases Conventions.question_iff.mp add with ⟨_,_,write,done⟩|⟨_,_,bad⟩
        · cases done
          exact ⟨mid,stage,((push_iff _ _).mp write).1⟩
        · contradiction
    · contradiction
  · rintro ⟨mid,stage,rfl⟩
    exact .inl ⟨mid,_,stage,.step .contexts (.step .replaceContexts .done)⟩

theorem stop {v : α} :
    Runs δ h (m.step mode x) f (.ok (.inr v)) ↔ Runs δ h (m.stage x) f (.ok (.inr v)) := by
  rw [step,Conventions.question_iff]
  constructor
  · rintro (⟨mid,next,stage,add⟩|⟨_,_,bad⟩)
    · cases next with
      | inr => cases add; exact stage
      | inl =>
        rcases Conventions.question_iff.mp add with ⟨_,_,_,done⟩|⟨_,_,bad⟩
        · cases done
        · contradiction
    · contradiction
  · exact fun stage => .inl ⟨_,_,stage,.done⟩

theorem abrupt {e : Abrupt} :
    Runs δ h (m.step mode x) f (.error e) ↔ Runs δ h (m.stage x) f (.error e) := by
  rw [step,Conventions.question_iff]
  constructor
  · rintro (⟨mid,next,stage,add⟩|⟨_,bad,eq⟩)
    · cases next with
      | inr => cases add
      | inl =>
        rcases Conventions.question_iff.mp add with ⟨_,_,_,done⟩|⟨_,write,_⟩
        · cases done
        · have := ((push_iff _ _).mp write).2
          contradiction
    · cases eq; exact bad
  · exact fun bad => .inr ⟨_,bad,rfl⟩

theorem stage_call :
    Runs δ h (m.stage x) f (.ok (.inl y)) ↔
      ∃ before request, Runs δ h (m.body x) before (.ok (.inl request)) ∧
        Runs δ (released before) (m.select request) f (.ok y) := by
  rw [stage,Conventions.question_iff]
  constructor
  · rintro (⟨mid,req,body,tail⟩|⟨_,_,bad⟩)
    · cases req with
      | inr => cases tail
      | inl req =>
        simp only [dispatch,Bind.bind,Conventions.question_iff,release_iff] at tail
        rcases tail with ⟨_,_,⟨rfl,_⟩,⟨_,_,selected,done⟩|⟨_,_,bad⟩⟩|⟨_,_,bad⟩
        · cases done; exact ⟨mid,req,body,selected⟩
        · contradiction
        · contradiction
    · contradiction
  · rintro ⟨mid,req,body,selected⟩
    refine .inl ⟨mid,_,body,?_⟩
    simp only [dispatch,Bind.bind,Conventions.question_iff,release_iff]
    exact .inl ⟨_,(),⟨rfl,trivial⟩,.inl ⟨_,_,selected,.done⟩⟩

/-- Every actual repeat transition to a callee has the stated bound,
regardless of how many prefatory effects the two stages performed. -/
theorem bound (step : Runs δ h (m.step .bounded x) f (.ok (.inl y))) :
    f.contexts.head? = some (m.frame y) ∧ f.contexts.length ≤ 2 := by
  obtain ⟨mid,_,rfl⟩ := transfer.mp step
  have ⟨size,_,current⟩ := compressed_spec (m.frame y :: mid.contexts)
  exact ⟨current.top.symm,size⟩

end Family
end Ecma262.Runtime.Tail.Resources.Effects
