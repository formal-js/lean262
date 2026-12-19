module

public import Ecma262.Runtime.TemplateAudit

@[expose] public section

namespace Ecma262.Runtime.TemplateSites
open Grammar TemplateAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {δ : Dispatch} {h mid next final : Heap} {r : Realm} {ctx : ExecutionContext}
    {site : TemplateSite} {literal : Node} {obj g : ObjectId} {i : Nat}
    {resume : Outcome Value → Program Completion} {response : Outcome Value}
    {cap : PromiseCapability} {task : Program Completion}

theorem command {cmd : Command α} (ran : Executes δ h cmd final out) :
    Extends (snapshot h) (snapshot final) :=
  history (Runs.step (k := Program.endWith) ran .done)

theorem async (start : AsyncRun δ h ctx cap task final) :
    Extends (snapshot h) (snapshot final) :=
  history (Runs.startAsync (k := Program.endWith) start .done)

theorem loop {body : σ → Program (σ ⊕ β)} (run : Repeats δ h state body final out) :
    Extends (snapshot h) (snapshot final) :=
  history (Runs.loop (k := Program.endWith) run .done)

/-- Registry entries persist even through a prefix which stops in the
middle of an expression, inside a loop, or at a nested async boundary. -/
theorem suspended {p : Program α} (stop : Suspends δ h p final point k) :
    Extends (snapshot h) (snapshot final) := by
  induction stop using Suspends.rec
    (motive_1 := fun {_} _ _ _ _ _ => True)
    (motive_2 := fun {_ _} _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ => True)
    (motive_5 := fun {_} _ _ _ _ _ => True)
  all_goals try exact True.intro
  case here => exact .refl _
  case yielded => exact .refl _
  case saveGenerator => exact id
  case step cmd _ _ => intro ih; exact (command cmd).trans ih
  case nested start _ _ ih => exact (async start).trans ih
  case afterLoop steps _ _ ih => exact (loop steps).trans ih
  case inLoop => assumption
  case nextIteration part _ _ ih => exact (history part).trans ih

/-- A live cache entry has a registered realm. This allows transfer
through registration of any fresh realm, even by a host program. -/
structure Live (h : Heap) (r : Realm) (site : TemplateSite) (obj : ObjectId) : Prop where
  realm : h.realms r.identity = some r
  stored : h.templates r.identity site = some obj

theorem Live.after (old : Live h r site obj) (more : Extends (snapshot h) (snapshot final)) :
    Live final r site obj :=
  ⟨more.realms old.realm,more.cached old.realm old.stored⟩

theorem Live.exact (old : Live h r site obj) (δ : Dispatch) (literal : Node) :
    Exact δ h (LiteralBounds.getTemplateObject r site literal) h obj :=
  fun _ _ => literal_hit old.stored

theorem live (arrays : Arrays δ) (valid : validTemplate literal = true)
    (registered : h.realms r.identity = some r)
    (first : Runs δ h (LiteralBounds.getTemplateObject r site literal) mid (.ok obj)) :
    Live mid r site obj := by
  obtain ⟨_,eq,hit⟩ := lookup arrays valid first
  cases eq
  exact ⟨(history first).realms registered,hit⟩

theorem until_pause {p : Program α} (arrays : Arrays δ) (valid : validTemplate literal = true)
    (registered : h.realms r.identity = some r)
    (first : Runs δ h (LiteralBounds.getTemplateObject r site literal) mid (.ok obj))
    (stop : Suspends δ mid p final point k) :
    Exact δ final (LiteralBounds.getTemplateObject r site literal) final obj :=
  ((live arrays valid registered first).after (suspended stop)).exact δ literal

def key (ctx : ExecutionContext) (path : List Nat) : TemplateSite :=
  ⟨ctx.templateRoot,path⟩

def visit (r : Realm) (path : List Nat) (literal : Node) : Program ObjectId := do
  let site := key (← currentContext) path
  LiteralBounds.getTemplateObject r site literal

theorem visit_iff (top : h.contexts.head? = some ctx) :
    Runs δ h (visit r path literal) final out ↔
      Runs δ h (LiteralBounds.getTemplateObject r (key ctx path) literal) final out := by
  unfold visit
  erw [EnvironmentRecords.context_iff]
  constructor
  · rintro ⟨_,eq,ran⟩
    cases Option.some.inj (eq.symm.trans top)
    exact ran
  · exact fun ran => ⟨ctx,top,ran⟩

theorem revisited (top : h.contexts.head? = some ctx) (old : Live h r (key ctx path) obj) :
    Exact δ h (visit r path literal) h obj := by
  intro last out
  rw [visit_iff top,literal_hit old.stored]

/-- The await continuation retains the interrupted execution context.
Arguments to the resume command may represent fulfillment or rejection. -/
def waiting (h : Heap) (stack : ContextStack) (i : Nat) (ctx : ExecutionContext)
    (cap : PromiseCapability) (resume : Outcome Value → Program Completion) : Heap :=
  {h with contexts := stack, suspensions := fun j =>
    if j = i then some ⟨ctx,cap,resume⟩ else h.suspensions j}

def restart (h : Heap) (i : Nat) : Heap :=
  {h with suspensions := fun j => if j = i then none else h.suspensions j}

theorem wait (stop : Suspends δ {h with contexts := active :: h.contexts}
      task mid (.awaitAt i) resume)
    (top : mid.contexts = ctx :: h.contexts) (fresh : mid.suspensions i = none)
    (old : Live h r (key ctx path) obj) :
    let parked := waiting mid h.contexts i ctx cap resume
    AsyncRun δ h active cap task parked ∧
    parked.suspensions i = some ⟨ctx,cap,resume⟩ ∧ Live parked r (key ctx path) obj :=
  ⟨.wait stop top fresh,by simp [waiting],old.after (async (.wait stop top fresh))⟩

theorem resume_async {s : AsyncSuspension} (found : h.suspensions i = some s)
    (old : Live h r (key s.context path) obj)
    (run : AsyncRun δ (restart h i) s.context s.capability (s.resume response) final) :
    Executes δ h (.resumeAsync i response) final (.ok ()) ∧
    Exact δ {(restart h i) with contexts := s.context :: h.contexts} (visit r path literal)
      {(restart h i) with contexts := s.context :: h.contexts} obj ∧
    Live final r (key s.context path) obj := by
  have step : Executes δ h (.resumeAsync i response) final (.ok ()) := .resumeAsync found run
  exact ⟨step,revisited rfl (old.after (.refl _)),old.after (command step)⟩

/-- Both generator suspension points, including nested await in an
async generator, preserve the source realm's template registry. -/
theorem pause_generator {frame : GeneratorFrame} (found : h.generators g = some frame)
    (stop : Suspends δ (h.beginGenerator g frame.context) (frame.resume response) mid point resume)
    (top : mid.contexts = ctx :: h.contexts) (old : Live h r (key ctx path) obj) :
    let parked := mid.pauseGenerator g h.contexts ⟨ctx,resume⟩ point
    Executes δ h (.driveGenerator g response) parked (.ok (.paused point)) ∧
    parked.generators g = some ⟨ctx,resume⟩ ∧ Live parked r (key ctx path) obj := by
  have ran := Executes.generatorPause found stop top
  exact ⟨ran,by cases point <;> simp [Heap.pauseGenerator,Heap.storeFrame],old.after (command ran)⟩

theorem resume_generator {frame : GeneratorFrame} (found : h.generators g = some frame)
    (old : Live h r (key frame.context path) obj)
    (run : Runs δ (h.beginGenerator g frame.context) (frame.resume response) final (.ok answer)) :
    Executes δ h (.driveGenerator g response) {final with contexts := h.contexts}
      (.ok (.finish answer)) ∧
    Exact δ (h.beginGenerator g frame.context) (visit r path literal)
      (h.beginGenerator g frame.context) obj ∧ Live final r (key frame.context path) obj :=
  ⟨.generatorFinish found run, revisited rfl (old.after (.refl _)), old.after (by have more := history run; exact more)⟩

end Ecma262.Runtime.TemplateSites
