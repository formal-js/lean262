module

public import Ecma262.Runtime.Tail.Resources.ForwardingTransport
public import Ecma262.Runtime.Tail.Resources.ForwardingCapture

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Forwarding
open SimpleAudit (split_suspension extend_suspension before)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

/-- The generator segment keeps its own frame and the *same* residual
program, including the handling of exceptions on a later resumption.
No premise is made about all future calls of the residual program. -/
structure Mobile (δ : Dispatch) (h : Heap) (ctx : ExecutionContext) (p : Program α) : Prop where
  run : ∀ ⦃xs ys : ContextStack⦄ ⦃f out⦄, getActiveScriptOrModule xs = getActiveScriptOrModule ys →
    Runs δ (stacked h (ctx :: xs)) p f out → f.contexts = ctx :: xs ∧
    Runs δ (stacked h (ctx :: ys)) p (stacked f (ctx :: ys)) out
  pause : ∀ ⦃xs ys : ContextStack⦄ ⦃f point k⦄, getActiveScriptOrModule xs = getActiveScriptOrModule ys →
    Suspends δ (stacked h (ctx :: xs)) p f point k → f.contexts = ctx :: xs ∧
    Suspends δ (stacked h (ctx :: ys)) p (stacked f (ctx :: ys)) point k

variable {δ : Dispatch} {h f : Heap} {ctx : ExecutionContext} {p : Program α} {k : α → Program β}
  {r : Realm} {v : Value}

theorem Mobile.finish (answer : Outcome α) : Mobile δ h ctx (.endWith answer) := by
  constructor
  · intro xs ys f out eq step
    cases step
    exact ⟨rfl,.done⟩
  · intro xs ys f pt k eq step
    cases step

theorem Mobile.immediate (ok : Transport δ h p)
    (immediate : ∀ xs f point q, ¬ Suspends δ (stacked h (ctx :: xs)) p f point q) :
    Mobile δ h ctx p := by
  constructor
  · intro xs ys f out eq step
    have same : Agreement (ctx :: xs) (ctx :: ys) := by
      refine ⟨rfl,?_⟩
      simp only [getActiveScriptOrModule,List.findSome?] at *
      rw [eq]
    exact ok same step
  · intro xs ys f pt k eq step
    exact False.elim (immediate xs f pt k step)

theorem Mobile.bind (first : Mobile δ h ctx p)
    (next : ∀ ⦃xs m x⦄, Runs δ (stacked h (ctx :: xs)) p m (.ok x) → Mobile δ m ctx (k x)) :
    Mobile δ h ctx (Program.bind p k) := by
  constructor
  · intro xs ys f out eq work
    rcases Conventions.question_iff.mp work with ⟨m,x,a,b⟩|⟨err,a,rfl⟩
    · obtain ⟨frame,moved⟩ := first.run eq a
      have same : stacked m (ctx :: xs) = m := by rw [← frame];rfl
      obtain ⟨top,after⟩ := (next a).run eq (same.symm ▸ b)
      exact ⟨top,moved.bind_normal after⟩
    · obtain ⟨frame,moved⟩ := first.run eq a
      exact ⟨frame,moved.bind_abrupt⟩
  · intro xs ys f pt resume eq work
    rcases split_suspension work with ⟨q,a,rfl⟩|⟨m,x,a,b⟩
    · obtain ⟨frame,moved⟩ := first.pause eq a
      exact ⟨frame,extend_suspension moved _⟩
    · obtain ⟨frame,moved⟩ := first.run eq a
      have same : stacked m (ctx :: xs) = m := by rw [← frame];rfl
      obtain ⟨top,after⟩ := (next a).pause eq (same.symm ▸ b)
      exact ⟨top,before moved after⟩

theorem Mobile.capture (ok : Mobile δ h ctx p) : Mobile δ h ctx p.capture := by
  constructor
  · intro xs ys f out eq work
    obtain ⟨ans,rfl,runs⟩ := ArgumentAudit.captured work
    obtain ⟨frame,moved⟩ := ok.run eq runs
    exact ⟨frame,moved.capture⟩
  · intro xs ys f pt q eq work
    obtain ⟨u,pause,rfl⟩ := capture_iff.mp work
    obtain ⟨frame,moved⟩ := ok.pause eq pause
    exact ⟨frame,ArrayFromAsync.pause_capture moved⟩

/-- The actual Yield abstract operation creates the same result in the
generator's realm and stops. An arbitrary completion handler remains
unexecuted and is saved verbatim, including abrupt resumptions. -/
theorem Mobile.yielding (normal : Enumeration.ResultMethods δ)
    (sync : (stacked h [ctx]).generatorKind = some false)
    (r : Realm) (v : Value) : Mobile δ h ctx (yieldOp r v) := by
  have localMode (xs : ContextStack) :
      (stacked h (ctx :: xs)).generatorKind = some false := sync
  constructor
  · intro xs ys f out eq work
    exact False.elim (GeneratorAudit.no_result normal (localMode xs) work)
  · intro xs ys f pt q eq work
    obtain ⟨id,fresh,rfl,rfl,rfl⟩ :=
      (GeneratorAudit.yield_iff normal (localMode xs)).mp work
    exact ⟨rfl,(GeneratorAudit.yield_iff normal (localMode ys)).mpr ⟨id,fresh,rfl,rfl,rfl⟩⟩

theorem Mobile.segment (normal : Enumeration.ResultMethods δ)
    (sync : (stacked h [ctx]).generatorKind = some false)
    (r : Realm) (v : Value) (resume : Outcome Value → Program α) :
    Mobile δ h ctx (Program.bind (yieldOp r v).capture resume) := by
  apply (Mobile.yielding normal sync r v).capture.bind
  intro xs m x work
  obtain ⟨ans,_,raw⟩ := ArgumentAudit.captured work
  exact False.elim (GeneratorAudit.no_result normal
    (h := stacked h (ctx :: xs)) sync raw)

end Ecma262.Runtime.Tail.Resources.Forwarding
