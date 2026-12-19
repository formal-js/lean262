module

public import Ecma262.Runtime.Tail.Resources.Fold
public import Ecma262.Runtime.HostLayer.Globals

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Effects
open EnvironmentRecords
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {h f : Heap} {p q : Program α} {k l : α → Program β}
  {s t : ContextStack} {out : Outcome α}

/-- A simulation across all heaps with the same non-stack data, running
frame and active ScriptOrModule. The two final stacks may both change.
This permits transitions that deliberately release or replace a frame. -/
def Replays (p q : Program α) : Prop :=
  ∀ ⦃δ : Dispatch⦄ ⦃h f : Heap⦄ ⦃out : Outcome α⦄ ⦃t : ContextStack⦄,
    Agreement h.contexts t → Runs δ h p f out →
      ∃ u, Agreement f.contexts u ∧ Runs δ {h with contexts := t} q {f with contexts := u} out

namespace Replays

theorem stable (ok : Stable p) : Replays p p := by
  intro δ h f out t agree steps
  obtain ⟨eq,work⟩ := ok agree steps
  exact ⟨t,eq.symm ▸ agree,work⟩

theorem bind (first : Replays p q) (next : ∀ a, Replays (k a) (l a)) :
    Replays (Program.bind p k) (Program.bind q l) := by
  intro δ h f out t agree steps
  rcases Conventions.question_iff.mp steps with ⟨m,a,before,after⟩|⟨e,bad,rfl⟩
  · obtain ⟨u,aligned,head⟩ := first agree before
    obtain ⟨v,last,tail⟩ := next a aligned after
    exact ⟨v,last,head.bind_normal tail⟩
  · obtain ⟨u,aligned,err⟩ := first agree bad
    exact ⟨u,aligned,err.bind_abrupt⟩

theorem loop {a b : σ → Program (σ ⊕ α)} (same : ∀ x, Replays (a x) (b x)) (x : σ) :
    Replays (Program.repeatFrom x a) (Program.repeatFrom x b) := by
  intro δ h f out t agree run
  have result := Conventions.repeat_iff.mp run
  suffices ∀ {t}, Agreement h.contexts t → ∃ u, Agreement f.contexts u ∧
      Repeats δ {h with contexts := t} x b {f with contexts := u} out by
    obtain ⟨u,last,work⟩ := this agree
    exact ⟨u,last,Conventions.repeat_iff.mpr work⟩
  refine iterate (fun h x f out => ∀ {t}, Agreement h.contexts t →
    ∃ u, Agreement f.contexts u ∧ Repeats δ {h with contexts := t} x b {f with contexts := u} out)
    ?_ ?_ ?_ result
  · intro h f state v step t yes
    obtain ⟨u,last,work⟩ := same state yes step
    exact ⟨u,last,.stop work⟩
  · intro h f state e step t yes
    obtain ⟨u,last,work⟩ := same state yes step
    exact ⟨u,last,.abrupt work⟩
  · intro h m f state next out step ih t yes
    obtain ⟨u,aligned,head⟩ := same state yes step
    obtain ⟨v,last,tail⟩ := ih aligned
    exact ⟨v,last,.more head tail⟩

/-- The enclosing caller is restored once. Finite normal and abrupt
executions have the same final heap, even if the inner stacks differ. -/
theorem enter (replay : Replays p q) (frame : ExecutionContext)
    (work : Runs δ h (withContext frame p) f out) :
    Runs δ h (withContext frame q) f out := by
  obtain ⟨m,body,rfl⟩ := GlobalAudit.restored.mp work
  obtain ⟨u,_,run⟩ := replay (h := {h with contexts := frame :: h.contexts})
    (t := frame :: h.contexts) ⟨rfl,rfl⟩ body
  exact GlobalAudit.restored.mpr ⟨_,run,rfl⟩

end Replays

theorem release (eq : Agreement s t) : Agreement (releaseTop s) (releaseTop t) := by
  have same : ∀ xs, getActiveScriptOrModule (releaseTop xs) = getActiveScriptOrModule xs := by
    intro xs
    cases xs <;> rfl
  refine ⟨?_,(same _).trans (eq.active.trans (same _).symm)⟩
  have top := eq.top
  cases s <;> cases t <;> simp only [List.head?_nil,List.head?_cons] at top <;> cases top <;> rfl

def released (h : Heap) := {h with contexts := releaseTop h.contexts}

theorem release_iff :
    Runs δ h prepareForTailCall f result ↔ f = released h ∧ result = .ok () := by
  change ReferenceRecords.run δ _ _ _ _ ↔ _
  rw [ReferenceRecords.run_prepare]
  rfl

theorem Replays.prepare : Replays prepareForTailCall prepareForTailCall := by
  intro δ h f out t agree steps
  obtain ⟨rfl,rfl⟩ := release_iff.mp steps
  exact ⟨_,release agree,release_iff.mpr ⟨rfl,rfl⟩⟩

inductive Mode where
  | growing
  | bounded

def Mode.keep : Mode → ContextStack → ContextStack
  | .growing => id
  | .bounded => compressed

theorem Mode.kept (m : Mode) (s : ContextStack) : Agreement s (m.keep s) := by
  cases m
  · exact ⟨rfl,rfl⟩
  · exact (compressed_spec _).2.2

def push (m : Mode) (next : ExecutionContext) : Program Unit := do
  let old ← Program.issue .contexts
  Program.issue (.replaceContexts (m.keep (next :: old)))

def pushed (m : Mode) (next : ExecutionContext) (h : Heap) : Heap :=
  {h with contexts := m.keep (next :: h.contexts)}

theorem push_iff (m : Mode) (next : ExecutionContext) :
    Runs δ h (push m next) f result ↔ f = pushed m next h ∧ result = .ok () := by
  constructor
  · intro work
    cases work with
    | step get tail =>
      obtain ⟨rfl,rfl⟩ := evidence get
      cases tail with
      | step write done => cases done; exact HostLayer.startup write
  · rintro ⟨rfl,rfl⟩
    exact .step .contexts (.step .replaceContexts .done)

theorem Replays.push (a b : Mode) (next : ExecutionContext) :
    Replays (push a next) (push b next) := by
  intro δ h f out t eq steps
  obtain ⟨rfl,rfl⟩ := (push_iff _ _).mp steps
  refine ⟨b.keep (next :: t),?_,(push_iff _ _).mpr ⟨rfl,rfl⟩⟩
  have x := (a.kept (next :: h.contexts)).symm
  have y := eq.push next
  have z := b.kept (next :: t)
  exact ⟨x.top.trans (y.top.trans z.top),x.active.trans (y.active.trans z.active)⟩

end Ecma262.Runtime.Tail.Resources.Effects
