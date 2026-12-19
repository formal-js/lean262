module

public import Ecma262.Runtime.SimpleAudit.Effects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SimpleAudit
open Grammar ReferenceRecords

/-- Compare the compiler's static decision to the post-GetValue
GetGeneratorKind of the draft. Absence and sync both bypass Await. -/
def matchesFrame (ρ : Env) (h : Heap) : Prop :=
  asyncMode ρ = h.generatorKind.getD false

def choose (r : Realm) (asyncMode : Bool) (v : Value) : Statement :=
  if asyncMode then awaitReturn r v else returnValue v

def checkKind (r : Realm) (v : Value) : Statement := do
  let kind ← Program.issue .generatorKind
  choose r (kind.getD false) v

def dynamicReturn (r : Realm) : Option Syntax.Expr → Statement
  | none => returnValue .undefined
  | some e => Program.bind (evalValue r (e.eval r)) (checkKind r)

variable {δ : Dispatch} {h mid final : Heap} {v : Value} {ρ : Env} {r : Realm}
    {e : Syntax.Expr} {out : Outcome Completion} {point : SuspensionPoint}
    {resume : Outcome Value → Statement}

private def Kind (h final : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .generatorKind, answer => final = h ∧ answer = .ok h.generatorKind
  | _, _, _ => True

private theorem kind (exec : Executes δ h cmd final answer) : Kind h final cmd answer := by
  cases exec <;> try exact True.intro
  exact ⟨rfl,rfl⟩

theorem check_run (same : matchesFrame ρ h) :
    Runs δ h (checkKind r v) final out ↔ Runs δ h (choose r (asyncMode ρ) v) final out := by
  unfold matchesFrame at same
  rw [same]
  constructor
  · intro proof
    cases proof with
    | step cmd tail =>
      obtain ⟨rfl,rfl⟩ := kind cmd
      exact tail
  · exact fun tail => .step .generatorKind tail

private def Immediate : {α : Type} → Command α → Prop
  | _, .suspendAt _ | _, .yieldValue _ => False
  | _, _ => True

private theorem step_first {cmd : Command α} {next : Outcome α → Statement}
    (direct : Immediate cmd) (paused : Suspends δ h (.step cmd next) final point resume) :
    ∃ mid x, Executes δ h cmd mid x ∧ Suspends δ mid (next x) final point resume := by
  cases paused with
  | here | yielded => exact False.elim direct
  | step first tail => exact ⟨_,_,first,tail⟩

theorem check_suspend (same : matchesFrame ρ h) :
    Suspends δ h (checkKind r v) final point resume ↔
      Suspends δ h (choose r (asyncMode ρ) v) final point resume := by
  unfold matchesFrame at same
  rw [same]
  constructor
  · intro proof
    obtain ⟨_,_,cmd,tail⟩ := step_first (cmd := .generatorKind) (next := fun x =>
      Program.bind (.endWith x) fun kind => choose r (kind.getD false) v) True.intro proof
    obtain ⟨rfl,rfl⟩ := kind cmd
    exact tail
  · exact fun tail => .step .generatorKind tail

theorem compiled_return (r : Realm) (ρ : Env) (e : Syntax.Expr) :
    ((Code.returning (some e)).program ρ).run r =
      Program.bind (evalValue r (e.eval r)) (choose r (asyncMode ρ)) := by
  cases mode : asyncMode ρ <;>
    simp only [Code.program,mode,Bool.false_eq_true,ite_true,ite_false] <;> rfl

/-- Only the heap *after* successful operand evaluation and GetValue
is inspected. Abrupt operands do not require a frame hypothesis. -/
theorem dynamic_run
    (same : ∀ mid v, evaluateValue δ r (e.eval r) h mid (.ok v) → matchesFrame ρ mid) :
    Runs δ h (dynamicReturn r (some e)) final out ↔
      Runs δ h (((Code.returning (some e)).program ρ).run r) final out := by
  rw [dynamicReturn,compiled_return,Conventions.question_iff,Conventions.question_iff]
  apply or_congr_left
  apply exists_congr
  intro mid
  apply exists_congr
  intro v
  apply and_congr_right
  intro run
  apply check_run
  apply same mid v
  rw [← run_eval]
  exact run

/-- Suspension inside the operand saves the statically selected
continuation in one program and a dynamic lookup in the other. Compare
the two only when the lookup point has actually been reached. -/
theorem dynamic_after_value (same : matchesFrame ρ mid) :
    (Runs δ mid (checkKind r v) final out ↔ Runs δ mid (choose r (asyncMode ρ) v) final out) ∧
    (Suspends δ mid (checkKind r v) final point resume ↔
      Suspends δ mid (choose r (asyncMode ρ) v) final point resume) :=
  ⟨check_run same,check_suspend same⟩

theorem empty_return :
    ((Code.returning none).program ρ).run r = dynamicReturn r none ∧
    (Runs δ h (dynamicReturn r none) final out ↔ final = h ∧ out = .ok (.returnValue .undefined)) ∧
    ¬Suspends δ h (dynamicReturn r none) final point resume := by
  refine ⟨rfl,EnvironmentRecords.finish_iff,?_⟩
  intro proof
  cases proof

theorem ordinary_frame {ctx : ExecutionContext} (active : h.contexts.head? = some ctx)
    (plain : ctx.generator = none) (flags : asyncMode ρ = false) : matchesFrame ρ h := by
  simp [matchesFrame,Heap.generatorKind,active,plain,flags]

theorem generator_frame {ctx : ExecutionContext} {g : ObjectId} {cell : Cell}
    (active : h.contexts.head? = some ctx)
    (gen : ctx.generator = some g) (found : h.objects g = some cell)
    (flags : asyncMode ρ = cell.hasInternalSlot .AsyncGeneratorState) :
    matchesFrame ρ h := by
  simp [matchesFrame,Heap.generatorKind_live active gen found,flags]

theorem resumed_frame {ctx : ExecutionContext} {g : ObjectId} {cell : Cell}
    (gen : ctx.generator = some g) (found : h.objects g = some cell)
    (flags : asyncMode ρ = cell.hasInternalSlot .AsyncGeneratorState) :
    matchesFrame ρ (h.beginGenerator g ctx) := generator_frame rfl gen found flags

/-- Releasing an ordinary activation retains its logical current
context. GetGeneratorKind cannot see through to a suspended async
generator underneath it. No restrictions on the lower frames. -/
theorem tail_caller {ctx : ExecutionContext} {below : ContextStack}
    (top : h.contexts = ctx :: below) (plain : ctx.generator = none)
    (flags : asyncMode ρ = false) :
    let after := {h with contexts := releaseTop h.contexts}
    matchesFrame ρ h ∧ Runs δ h prepareForTailCall after (.ok ()) ∧
      after.generatorKind = none ∧ matchesFrame ρ after := by
  intro after
  have kind : after.generatorKind = none := by
    simp [after,Heap.generatorKind,top,releaseTop]
  exact ⟨ordinary_frame (ctx := ctx) (by rw [top]; rfl) plain flags,
    .step .contexts (.step .replaceContexts .done),kind,by simp [matchesFrame,flags,kind]⟩

end Ecma262.Runtime.SimpleAudit
