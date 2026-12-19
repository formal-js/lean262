module

public import Ecma262.Runtime.WeakModel.Agreement

@[expose] public section

namespace Ecma262.Runtime.WeakModel
open WeakProcessing WeakContinuity.Extended

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {Q : Type u} {p : Continuation Q} {w : World} {t : FutureTrace Q}
  {δ : Dispatch} {xs ys : Targets} {h f : Heap} {out : Outcome Value} {v : Value}

/-- Put the ordinary, unedited program at every action of the future.
The only mask lookup is now in the primitive command semantics. -/
theorem original_action (act : Action) :
    Runs (obliviousDispatch δ xs) h (act.program xs) f out ↔
      Runs (obliviousDispatch δ xs) h (act.program []) f out := by
  cases act <;> try rfl
  simp only [Action.program,Query.ordinary_deref,Query.deref_iff (oblivious_compatible _ _),direct]

def LogAt (p : Continuation Q) (t : FutureTrace Q) (xs : Targets)
    (i : Nat) (op : Transition Q) (es : List Event) :=
  Recording.Runs @emit (obliviousDispatch (p.dispatch op.agent) (p.names.targets op.agent xs))
    (t.heaps i op.agent) (op.action.program []) (t.heaps (i+1) op.agent) op.result es

theorem Hypothetical.logs (future : Hypothetical p w xs t)
    (atStep : t.action i = some op) : ∃ es, LogAt p t xs i op es := by
  have step := future.steps i
  unfold Advances at step
  rw [atStep] at step
  exact Recording.record @emit ((original_action _).mp step.2.2.2)

/-- The local name is the one used in the dereference. Mask membership
is compared on its world identity. There can be infinitely many ticks,
each containing a finite derivation and its own callback tree. -/
theorem Hypothetical.replay (future : Hypothetical p w xs t)
    (agree : ∀ i op, t.action i = some op → ∃ es, LogAt p t xs i op es ∧
      ∀ x answer, Event.read x answer ∈ es →
        (p.names.name op.agent x ∈ xs ↔ p.names.name op.agent x ∈ ys)) :
    Hypothetical p w ys t := by
  refine ⟨future.start,future.same,?_,future.admissible⟩
  intro i
  have step := future.steps i
  unfold Advances at step ⊢
  cases now : t.action i <;> rw [now] at step
  · exact step
  rename_i op
  obtain ⟨es,logged,uses⟩ := agree i op now
  refine ⟨step.1,step.2.1,step.2.2.1,(original_action _).mpr ?_⟩
  apply Recording.Runs.erase (log := es) (emit := @emit)
  apply transfer logged
  intro x answer mem
  rw [Names.mem_targets,Names.mem_targets]
  exact uses x answer mem

def Dependent (p : Continuation Q) (t : FutureTrace Q) (xs : Targets)
    (P : Value → Prop) : Prop :=
  ∀ i op, t.action i = some op → ∃ es, LogAt p t xs i op es ∧
    ∀ x answer, Event.read x answer ∈ es → P (p.names.name op.agent x)

/-- Non-circular sufficient rule for individual liveness. The ordinary
future may include indirect dereferences. If a proposed dead set cuts
any of those reads, an already live dependency refutes it. If it cuts
none, replay the observing execution, including all its host choices. -/
theorem observed_live (ordinary : Hypothetical p w [] t)
    (seen : observes p t v) (reads : Dependent p t [] (IndividuallyLive p w)) :
    IndividuallyLive p w v := by
  intro xs ids mem
  apply Classical.byContradiction
  intro dead
  refine dead (.inr ⟨t,ordinary.replay ?_,v,mem,seen⟩)
  intro i op here
  obtain ⟨es,log,prior⟩ := reads i op here
  refine ⟨es,log,fun x ans read => ⟨fun no => False.elim (List.not_mem_nil no),?_⟩⟩
  exact fun hit => False.elim (dead (prior _ _ read xs ids hit))

/-- Iterating the rule only along a well-founded proof tree allows
multiple dependencies and observations by different agents. -/
inductive Supported (p : Continuation Q) (w : World) : Value → Prop where
  | kept (a : Nat) (localValue : Value) (live : localValue ∈ (w a).keptAlive) :
      Supported p w (p.names.name a localValue)
  | seen {t : FutureTrace Q} {v : Value} (future : Hypothetical p w [] t) (use : observes p t v)
      (logs : Nat → List Event)
      (valid : ∀ i op, t.action i = some op → LogAt p t [] i op (logs i))
      (depends : ∀ i op, t.action i = some op → ∀ x answer,
        Event.read x answer ∈ logs i → Supported p w (p.names.name op.agent x)) :
      Supported p w v

theorem Supported.live (proof : Supported p w v) : IndividuallyLive p w v := by
  induction proof with
  | kept a x live => exact fun _ _ mem => .inl ⟨a,x,mem,live⟩
  | seen future use logs valid _ ih =>
    exact observed_live future use (fun i op atI => ⟨logs i,valid i op atI,ih i op atI⟩)

theorem Supported.excluded (proof : Supported p w v) (s : Sweep p w) :
    v ∉ s.targets := fun member => s.dead (proof.live _ s.allowed member)

end Ecma262.Runtime.WeakModel
