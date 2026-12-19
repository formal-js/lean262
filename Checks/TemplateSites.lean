import Ecma262.Runtime.TemplateSites
import Checks.Template

namespace Checks.TemplateSites
open Ecma262 Ecma262.Runtime Ecma262.Grammar Ecma262.Runtime.TemplateSites

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : ExecutionContext} {h : Heap} {path : List Nat}
    {obj raw g : ObjectId} {δ : Dispatch} {i j : Nat}

def badEscape := Template.literal true Template.invalid

/-- An actual tagged template containing an invalid escape has an
undefined cooked entry and retains its two raw code units. A fresh
activation can read it with the same root and relative path. -/
theorem revisit (top : h.contexts.head? = some ctx)
    (registered : h.realms ctx.realm.identity = some ctx.realm)
    (empty : h.templates ctx.realm.identity (key ctx path) = none)
    (first : h.objects obj = none) (second : h.objects raw = none) (diff : raw ≠ obj) :
    ∃ ready, Runs (ecmaDispatch ctx.realm) h (visit ctx.realm path badEscape) ready (.ok obj) ∧
      TemplateAudit.Built ctx.realm [⟨none,lit "\\x"⟩] obj raw ready ∧
      ∀ other : ExecutionContext, other.templateRoot = ctx.templateRoot →
        other.realm.identity = ctx.realm.identity →
        let next := {ready with contexts := other :: ready.contexts}
        TemplateAudit.Exact (ecmaDispatch ctx.realm) next (visit other.realm path badEscape)
          next obj := by
  obtain ⟨ready,run,built,seen⟩ := install (TemplateAudit.ecma ctx.realm {} {} none)
    top registered Template.invalid_only_tagged.1 Template.invalid_cooked_preserves_raw
    empty first second diff
  exact ⟨ready,run,built,fun other root realm => transfer seen (.refl _) rfl realm.symm
    (by simp [Ecma262.Runtime.TemplateSites.key,root])⟩

def returnObject (o : ObjectId) (_ : Outcome Value) : Program Completion :=
  .done (.returnValue (.object o))

def generator (ctx : ExecutionContext) (path : List Nat) (_ : Outcome Value) :
    Program Completion := do
  let o ← visit ctx.realm path badEscape
  return .returnValue (.object o)

/-- Yield, save a continuation, reload its context, then actually use
GetTemplateObject and return the original object through driveGenerator. -/
theorem yield_resume (old : Live h ctx.realm (key ctx path) obj)
    (g : ObjectId) (v : Value) (response : Outcome Value) :
    let start := h.storeFrame g (some ⟨ctx,fun _ => .step (.yieldValue v) (generator ctx path)⟩)
    ∃ parked final, Executes δ start (.driveGenerator g (.ok .undefined))
        parked (.ok (.paused (.yielding v))) ∧
      Executes δ parked (.driveGenerator g response) final
        (.ok (.finish (.returnValue (.object obj)))) ∧
      Live final ctx.realm (key ctx path) obj := by
  intro start
  have found : start.generators g =
      some ⟨ctx,fun _ => .step (.yieldValue v) (generator ctx path)⟩ := by
    simp [start,Heap.storeFrame]
  have startLive : Live start ctx.realm (key ctx path) obj := old.after (.refl _)
  obtain ⟨one,saved,live⟩ := pause_generator (δ := δ) (response := .ok .undefined)
    (point := .yielding v) (resume := generator ctx path) found .yielded rfl startLive
  generalize hp : Heap.pauseGenerator _ _ _ _ _ = parked at one saved live
  let running := parked.beginGenerator g ctx
  have inFrame : Live running ctx.realm (key ctx path) obj := live.after (.refl _)
  have run : Runs δ running (generator ctx path response) running
      (.ok (.returnValue (.object obj))) :=
    Runs.bind_normal (revisited rfl inFrame).run .done
  exact ⟨parked,_,one,.generatorFinish saved run,inFrame.after (.refl _)⟩

def awaitAgain (ctx : ExecutionContext) (path : List Nat) (j : Nat) (_ : Outcome Value) :
    Program Completion := do
  let o ← visit ctx.realm path badEscape
  Program.step (.suspendAt j) (returnObject o)

private theorem get_and_wait (old : Live h ctx.realm (key ctx path) obj)
    (response : Outcome Value) (j : Nat) :
    let active := {h with contexts := ctx :: h.contexts}
    Suspends δ active (awaitAgain ctx path j response) active (.awaitAt j) (returnObject obj) := by
  intro active
  apply Suspends.step .contexts
  apply Suspends.step .resolve
  apply Suspends.step .templateObject
  have eq : active.templates ctx.realm.identity (key ctx path) = some obj := old.stored
  erw [eq]
  exact .here

/-- A resumed await obtains the cached object, suspends a second time,
and carries that very object in the continuation at the second index. -/
theorem await_resume (old : Live h ctx.realm (key ctx path) obj) (cap : PromiseCapability)
    (empty : h.suspensions i = none) (next : h.suspensions j = none) (diff : j ≠ i)
    (response : Outcome Value) :
    ∃ parked final, AsyncRun δ h ctx cap (.step (.suspendAt i) (awaitAgain ctx path j)) parked ∧
      Executes δ parked (.resumeAsync i response) final (.ok ()) ∧
      final.suspensions i = none ∧
      final.suspensions j = some ⟨ctx,cap,returnObject obj⟩ ∧
      Live final ctx.realm (key ctx path) obj := by
  obtain ⟨start,saved,live⟩ := wait (δ := δ) (cap := cap) (i := i) (active := ctx)
    (task := .step (.suspendAt i) (awaitAgain ctx path j)) .here rfl empty old
  generalize hp : waiting _ _ _ _ _ _ = parked at start saved live
  have renewed : Live (restart parked i) ctx.realm (key ctx path) obj := live.after (.refl _)
  have fresh : (restart parked i).suspensions j = none := by
    rw [← hp]
    simp [waiting,restart,diff,next]
  obtain ⟨again,waitingNext,remains⟩ :=
    wait (cap := cap) (get_and_wait (δ := δ) renewed response j) rfl fresh renewed
  refine ⟨parked,_,start,.resumeAsync saved again,?_,waitingNext,remains⟩
  simp [waiting,restart,Ne.symm diff]

/-- A module with a prior context is unlinked and then entered by the
actual DFS step. The template root is unchanged when Link allocates
a replacement environment. No freshness assumption on the counter. -/
theorem link_again (m : ModuleId) (original : ModuleRecord)
    (found : h.modules m = some original) (active : original.status = .linking)
    (saved : original.context = some ctx) {tree : Node} {info : ModuleSyntax}
    (source : original.code = .source tree info awaits)
    (has : tree.contains .TemplateLiteral = true) (env : EnvId)
    (init synthetic : ModuleId → Program Unit) :
    ∃ reset entered x state,
      Runs δ h (ModuleLink.rollback [m]) reset (.ok ()) ∧
      Runs δ reset (ModuleLink.step init synthetic ⟨[.enter m],[],0⟩) entered (.ok (.inl state)) ∧
      entered.modules m = some x ∧ x.status = .linking ∧ x.code = original.code ∧
      TemplateAudit.Exact δ entered (moduleTemplateRoot tree x.context) entered ctx.templateRoot ∧
      key (moduleContext original.realm m env ctx.templateRoot) path = key ctx path := by
  let unlinked := {original with status := .unlinked}
  let linking := {unlinked with status := .linking, dfsAncestorIndex := some 0}
  let reset := h.setModule m unlinked
  have now : reset.modules m = some unlinked := by simp [reset,Heap.setModule]
  refine ⟨reset,reset.setModule m linking,linking,
    ⟨[.visit m 0 unlinked.requests],[m],1⟩,?_,?_,by simp [Heap.setModule],rfl,rfl,?_,rfl⟩
  · rw [ModuleLink.rollback]
    refine .step (.readModule found) ?_
    dsimp only [Program.bind]
    rw [ite_eq_right (by simp [active])]
    exact .step (.writeModule found) .done
  · rw [ModuleLink.step]
    refine .step (.readModule now) ?_
    have cyclic : unlinked.cyclic = true := by
      change original.cyclic = true
      simp [ModuleRecord.cyclic,source]
    dsimp only [Program.bind]
    rw [ite_eq_right (by simp [cyclic])]
    exact .step (.writeModule now) .done
  · change TemplateAudit.Exact δ _ (moduleTemplateRoot tree original.context) _ ctx.templateRoot
    rw [saved]
    exact reused has _ _ _

end Checks.TemplateSites
