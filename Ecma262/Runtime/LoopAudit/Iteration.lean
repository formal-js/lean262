module

public import Ecma262.Runtime.LoopAudit.Environment
public import Ecma262.Runtime.ArgumentAudit.Spread

@[expose] public section

namespace Ecma262.Runtime.LoopAudit
open ReferenceRecords
open ArgumentAudit (followed_assoc)

def Advances (labels : List JSString) : Completion → Prop
  | .normal _ | .continueLoop _ none => True
  | .continueLoop _ (some l) => l ∈ labels
  | _ => False

instance (labels : List JSString) (c : Completion) : Decidable (Advances labels c) := by
  rcases c with _|_|_|_|⟨_,_|_⟩ <;> simp only [Advances] <;> infer_instance

theorem continues (labels : List JSString) (c : Completion) :
    c.loopContinues labels = true ↔ Advances labels c := by
  rcases c with _|_|_|_|⟨_,_|_⟩ <;> simp [Completion.loopContinues,Advances]

abbrev Step := Value → Effect (Value ⊕ Completion)

/-- A derivation records all intervening heaps and accumulator values.
A next step, a returned Completion Record and a program-level abrupt
completion are distinguished. No bound on the number of iterations. -/
inductive Iterations (step : Step) : Value → Effect Completion
  | finish (last : step acc h final (.ok (.inr answer))) :
      Iterations step acc h final (.ok answer)
  | failed (last : step acc h final (.error err)) :
      Iterations step acc h final (.error err)
  | more (first : step acc h mid (.ok (.inl next)))
      (later : Iterations step next mid final answer) : Iterations step acc h final answer

variable {δ : Dispatch} {r : Realm} {body : Statement} {labels names : List JSString}
    {test : Evaluation} {check inc : Option Evaluation} {h final : Heap} {step : Step}
    {acc : Value} {out : Outcome Completion}

theorem run_repeat (initial : Value) (program : Value → Program (Value ⊕ Completion)) :
    run δ (Program.repeatFrom initial program) = Iterations (fun v => run δ (program v)) initial := by
  funext h final answer
  apply propext
  rw [run,Conventions.repeat_iff]
  constructor
  · exact EnvironmentRecords.iterate (fun h acc final answer =>
      Iterations (fun v => run δ (program v)) acc h final answer)
      (fun ran => .finish ran) (fun ran => .failed ran) (fun ran rest => .more ran rest)
  · intro steps
    induction steps with
    | finish last => exact .stop last
    | failed last => exact .abrupt last
    | more first _ ih => exact .more first ih

theorem Iterations.unroll :
    Iterations step acc h final out ↔
      (∃ answer, step acc h final (.ok (.inr answer)) ∧ out = .ok answer) ∨
      (∃ err, step acc h final (.error err) ∧ out = .error err) ∨
      ∃ mid next, step acc h mid (.ok (.inl next)) ∧ Iterations step next mid final out := by
  constructor
  · intro steps
    cases steps with
    | finish last => exact .inl ⟨_,last,rfl⟩
    | failed last => exact .inr (.inl ⟨_,last,rfl⟩)
    | more first later => exact .inr (.inr ⟨_,_,first,later⟩)
  · rintro (⟨_,last,rfl⟩|⟨_,last,rfl⟩|⟨_,_,first,later⟩)
    · exact .finish last
    · exact .failed last
    · exact .more first later

/-- If the body breaks, returns, throws, or continues an outer loop,
neither a do-while test nor a for-loop increment is evaluated. -/
def bodyStep (δ : Dispatch) (stmt : Statement) (labels : List JSString) (next : Step) : Step :=
  fun prior => followed (run δ stmt) fun c =>
    if Advances labels c then next (c.value.getD prior)
    else success (.inr (c.updateEmpty prior))

def guardStep (δ : Dispatch) (r : Realm) (test : Evaluation) (yes : Step) : Step :=
  fun prior => followed (evaluateValue δ r test) fun v =>
    if v.toBoolean r.options.web then yes prior
    else success (.inr (.normal (some prior)))

def again : Step := fun v => success (.inl v)

def whileStep (δ : Dispatch) (r : Realm) (test : Evaluation) (stmt : Statement)
    (labels : List JSString) : Step :=
  guardStep δ r test (bodyStep δ stmt labels again)

def doStep (δ : Dispatch) (r : Realm) (stmt : Statement) (test : Evaluation)
    (labels : List JSString) : Step :=
  bodyStep δ stmt labels (guardStep δ r test again)

def increment (δ : Dispatch) (r : Realm) (names : List JSString)
    (inc : Option Evaluation) : Step :=
  fun prior => followed (perIteration δ names) fun _ =>
    match inc with
    | none => again prior
    | some e => followed (evaluateValue δ r e) fun _ => again prior

def forStep (δ : Dispatch) (r : Realm) (test inc : Option Evaluation)
    (stmt : Statement) (names labels : List JSString) : Step :=
  let yes := bodyStep δ stmt labels (increment δ r names inc)
  match test with
  | none => yes
  | some e => guardStep δ r e yes

def forExecution (δ : Dispatch) (r : Realm) (test inc : Option Evaluation)
    (stmt : Statement) (names labels : List JSString) : Effect Completion :=
  followed (perIteration δ names) fun _ =>
    Iterations (forStep δ r test inc stmt names labels) .undefined

theorem run_while :
    run δ (whileLoop r test body labels) = Iterations (whileStep δ r test body labels) .undefined := by
  simp only [whileLoop,run_repeat,testCondition,
    pure,Bind.bind,run_bind,run_if,run_eval,run_done,followed_assoc,followed_success,
    continues]
  rfl

theorem run_doWhile :
    run δ (doWhileLoop r body test labels) = Iterations (doStep δ r body test labels) .undefined := by
  simp only [doWhileLoop,run_repeat,testCondition,
    pure,Bind.bind,run_bind,run_if,run_eval,run_done,followed_assoc,followed_success,
    continues]
  rfl

theorem run_forBody :
    run δ (forBody r check inc body names labels) = forExecution δ r check inc body names labels := by
  cases check <;> cases inc <;>
    simp only [forBody,run_repeat,
      testCondition,pure,Bind.bind,run_bind,run_if,run_eval,run_done,followed_assoc,
      followed_success,continues,run_perIteration] <;> rfl


/-- Loop exits, including outward break and continue, always have a
value. The no-value case can occur in a body completion, not in the
Completion Record returned by the loop evaluation. -/
def Filled (step : Step) : Prop :=
  ∀ acc h final c, step acc h final (.ok (.inr c)) → ∃ v, c.value = some v

theorem Filled.iterations (ok : Filled step)
    (ran : Iterations step acc h final (.ok answer)) : ∃ v, answer.value = some v := by
  generalize success : (Except.ok answer : Outcome Completion) = out at ran
  induction ran with
  | finish last => cases success; exact ok _ _ _ _ last
  | failed => contradiction
  | more _ _ ih => exact ih success

theorem filled_again : Filled again := by
  intro _ _ _ _ endRun
  obtain ⟨_,eq⟩ := endRun
  cases eq

theorem Filled.bodyStep (ok : Filled step) : Filled (bodyStep δ body labels step) := by
  intro prior h final c exit
  obtain ⟨mid,result,_,last⟩ := followed_ok.mp exit
  split at last
  · exact ok _ _ _ _ last
  · obtain ⟨_,eq⟩ := last
    cases eq
    exact ⟨_,Completion.update_fills ..⟩

theorem Filled.guardStep (ok : Filled step) : Filled (guardStep δ r test step) := by
  intro prior h final c exit
  obtain ⟨mid,v,_,last⟩ := followed_ok.mp exit
  split at last
  · exact ok _ _ _ _ last
  · obtain ⟨_,eq⟩ := last
    cases eq
    exact ⟨_,rfl⟩

theorem filled_increment : Filled (increment δ r names inc) := by
  intro prior h final c exit
  obtain ⟨mid,_,_,last⟩ := followed_ok.mp exit
  cases inc with
  | none => exact filled_again _ _ _ _ last
  | some e =>
    obtain ⟨_,_,_,again⟩ := followed_ok.mp last
    exact filled_again _ _ _ _ again

theorem filled_forBody (ran : Runs δ h (forBody r check inc body names labels)
    final (.ok answer)) : ∃ v, answer.value = some v := by
  change run δ _ _ _ _ at ran
  rw [run_forBody,forExecution,followed_ok] at ran
  obtain ⟨_,_,_,rest⟩ := ran
  refine Filled.iterations ?_ rest
  cases check with
  | none => exact filled_increment.bodyStep
  | some _ => exact filled_increment.bodyStep.guardStep

theorem filled_while (ran : Runs δ h (whileLoop r test body labels) final (.ok answer)) :
    ∃ v, answer.value = some v := by
  change run δ _ _ _ _ at ran
  rw [run_while] at ran
  exact filled_again.bodyStep.guardStep.iterations ran

theorem filled_doWhile (ran : Runs δ h (doWhileLoop r body test labels) final (.ok answer)) :
    ∃ v, answer.value = some v := by
  change run δ _ _ _ _ at ran
  rw [run_doWhile] at ran
  exact filled_again.guardStep.bodyStep.iterations ran

end Ecma262.Runtime.LoopAudit
