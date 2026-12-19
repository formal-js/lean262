module

public import Ecma262.Runtime.LoopAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.WhileAudit
open LoopAudit ReferenceRecords
open ScriptSyntax (loopBody)
open ArgumentAudit (followed_assoc)

/-- WhileLoopEvaluation starts with the test. DoWhileLoopEvaluation
starts with the statement. Both alternate the same two operations. -/
inductive Phase where
  | test | body
  deriving DecidableEq

def Phase.other : Phase → Phase
  | .test => .body
  | .body => .test

theorem Phase.twice (p : Phase) : p.other.other = p := by cases p <;> rfl

/-- A finite derivation in the order of the two draft algorithms.
The current iteration result is a language value, including undefined.
A failed Evaluation, failed GetValue and non-continuing Completion
Record have separate rules, recording the heap where each exits. -/
inductive Finishes (δ : Dispatch) (r : Realm) (test : Evaluation) (stmt : Statement)
    (labels : List JSString) : Phase → Value → Effect Completion
  | evalError (failed : Runs δ h test final (.error err)) :
      Finishes δ r test stmt labels .test prior h final (.error err)
  | readError (evaluated : Runs δ h test mid (.ok ref))
      (failed : Runs δ mid (getValue r ref) final (.error err)) :
      Finishes δ r test stmt labels .test prior h final (.error err)
  | done (evaluated : Runs δ h test mid (.ok ref))
      (read : Runs δ mid (getValue r ref) final (.ok value))
      (stop : value.toBoolean r.options.web = false) :
      Finishes δ r test stmt labels .test prior h final (.ok (.normal (some prior)))
  | enter (evaluated : Runs δ h test mid (.ok ref))
      (read : Runs δ mid (getValue r ref) after (.ok value))
      (go : value.toBoolean r.options.web = true)
      (rest : Finishes δ r test stmt labels .body prior after final out) :
      Finishes δ r test stmt labels .test prior h final out
  | bodyError (failed : Runs δ h stmt final (.error err)) :
      Finishes δ r test stmt labels .body prior h final (.error err)
  | exit (body : Runs δ h stmt final (.ok c)) (stop : ¬Advances labels c) :
      Finishes δ r test stmt labels .body prior h final (.ok (c.updateEmpty prior))
  | advance (body : Runs δ h stmt mid (.ok c)) (go : Advances labels c)
      (rest : Finishes δ r test stmt labels .test (c.value.getD prior) mid final out) :
      Finishes δ r test stmt labels .body prior h final out

variable {δ : Dispatch} {r : Realm} {test : Evaluation} {stmt : Statement} {labels : List JSString}
    {p : Phase} {prior : Value} {h final : Heap} {out : Outcome Completion}

abbrev Continuation := Value → Effect Completion

def stage (δ : Dispatch) (r : Realm) (test : Evaluation) (stmt : Statement)
    (labels : List JSString) (p : Phase) (next : Continuation) : Continuation :=
  match p with
  | .test => fun prior => followed (run δ test) fun ref =>
      followed (run δ (getValue r ref)) fun v =>
        if v.toBoolean r.options.web then next prior else success (.normal (some prior))
  | .body => fun prior => followed (run δ stmt) fun c =>
      if Advances labels c then next (c.value.getD prior) else success (c.updateEmpty prior)

private theorem prepend {next : Continuation}
    (step : stage δ r test stmt labels p next prior h final out)
    (finish : ∀ v mid, next v mid final out → Finishes δ r test stmt labels p.other v mid final out) :
    Finishes δ r test stmt labels p prior h final out := by
  cases p with
  | test =>
    rcases step with ⟨mid,ref,eval,next⟩ | ⟨_,err,rfl⟩
    · rcases next with ⟨after,v,read,decision⟩ | ⟨_,err,rfl⟩
      · split at decision
        · exact .enter eval read (by assumption) (finish _ _ decision)
        · obtain ⟨rfl,rfl⟩ := decision
          exact .done eval read (Bool.eq_false_iff.mpr (by assumption))
      · exact .readError eval err
    · exact .evalError err
  | body =>
    rcases step with ⟨mid,c,run,decision⟩ | ⟨_,err,rfl⟩
    · split at decision
      · exact .advance run (by assumption) (finish _ _ decision)
      · obtain ⟨rfl,rfl⟩ := decision
        exact .exit run (by assumption)
    · exact .bodyError err

private def resume (next : Continuation) : Value ⊕ Completion → Effect Completion
  | .inl v => next v
  | .inr c => success c

private def chain (step : Step) (next : Continuation) : Continuation :=
  fun v => followed (step v) (resume next)

private def layer (δ : Dispatch) (r : Realm) (test : Evaluation) (stmt : Statement)
    (labels : List JSString) : Phase → Step → Step
  | .test => guardStep δ r test
  | .body => bodyStep δ stmt labels

private theorem stage_chain (p : Phase) (step : Step) (next : Continuation) :
    chain (layer δ r test stmt labels p step) next =
      stage δ r test stmt labels p (chain step next) := by
  funext v
  cases p
  · simp only [chain,layer,guardStep,stage,evaluateValue,followed_assoc,run_value]
    congr 1;funext ref
    congr 1;funext value
    split <;> simp only [followed_success,resume]
  · simp only [chain,layer,bodyStep,stage,followed_assoc]
    congr 1;funext c
    split <;> simp only [followed_success,resume]

def cycle (δ : Dispatch) (r : Realm) (test : Evaluation) (stmt : Statement)
    (labels : List JSString) (p : Phase) : Step :=
  layer δ r test stmt labels p (layer δ r test stmt labels p.other again)

private theorem chain_cycle (p : Phase) (next : Continuation) :
    chain (cycle δ r test stmt labels p) next =
      stage δ r test stmt labels p (stage δ r test stmt labels p.other next) := by
  rw [cycle,stage_chain,stage_chain]
  have same : chain again next = next := by
    funext v
    exact followed_success _ _
  rw [same]

private theorem unpack (step : Step) : Iterations step = chain step (Iterations step) := by
  funext v mid final out
  apply propext
  constructor
  · intro proof
    cases proof with
    | finish last => exact .inl ⟨_,_,last,rfl,rfl⟩
    | failed err => exact .inr ⟨_,err,rfl⟩
    | more first later => exact .inl ⟨_,_,first,later⟩
  · rintro (⟨_,_|_,first,last⟩|⟨_,err,rfl⟩)
    · exact .more first last
    · obtain ⟨rfl,rfl⟩ := last
      exact .finish first
    · exact .failed err

private theorem unroll (p : Phase) :
    Iterations (cycle δ r test stmt labels p) =
      stage δ r test stmt labels p (stage δ r test stmt labels p.other
        (Iterations (cycle δ r test stmt labels p))) :=
  (unpack _).trans (chain_cycle _ _)

private theorem of_iterations (proof : Iterations (cycle δ r test stmt labels p) prior h final out) :
    Finishes δ r test stmt labels p prior h final out := by
  have both (v h final out)
      (steps : chain (cycle δ r test stmt labels p) (Finishes δ r test stmt labels p)
          v h final out) : Finishes δ r test stmt labels p v h final out := by
    rw [chain_cycle] at steps
    apply prepend steps
    intro w mid second
    exact prepend second (by rw [Phase.twice];exact fun _ _ h => h)
  induction proof with
  | finish last => exact both _ _ _ _ (.inl ⟨_,_,last,rfl,rfl⟩)
  | failed err => exact both _ _ _ _ (.inr ⟨_,err,rfl⟩)
  | more first _ ih => exact both _ _ _ _ (.inl ⟨_,_,first,ih⟩)

/-- The same trace can start a new two-operation iteration or finish
the second half of the preceding one. This also covers errors halfway
through a cycle. -/
private theorem Finishes.iterations (proof : Finishes δ r test stmt labels p prior h final out) :
    Iterations (cycle δ r test stmt labels p) prior h final out ∧
      stage δ r test stmt labels p (Iterations (cycle δ r test stmt labels p.other))
        prior h final out := by
  induction proof with
  | evalError failed | bodyError failed =>
    constructor
    · rw [unroll]; exact .inr ⟨_,failed,rfl⟩
    · exact .inr ⟨_,failed,rfl⟩
  | readError eval failed =>
    constructor
    · rw [unroll]; exact .inl ⟨_,_,eval,.inr ⟨_,failed,rfl⟩⟩
    · exact .inl ⟨_,_,eval,.inr ⟨_,failed,rfl⟩⟩
  | done eval read stop =>
    constructor
    · rw [unroll]
      exact .inl ⟨_,_,eval,.inl ⟨_,_,read,by dsimp only; rw [stop]; exact ⟨rfl,rfl⟩⟩⟩
    · exact .inl ⟨_,_,eval,.inl ⟨_,_,read,by dsimp only; rw [stop]; exact ⟨rfl,rfl⟩⟩⟩
  | enter eval read go _ ih =>
    constructor
    · rw [unroll]
      exact .inl ⟨_,_,eval,.inl ⟨_,_,read,by dsimp only; rw [ite_eq_left go]; exact ih.2⟩⟩
    · exact .inl ⟨_,_,eval,.inl ⟨_,_,read,by dsimp only; rw [ite_eq_left go]; exact ih.1⟩⟩
  | exit body stop =>
    constructor
    · rw [unroll]
      exact .inl ⟨_,_,body,by dsimp only; rw [ite_eq_right stop]; exact ⟨rfl,rfl⟩⟩
    · exact .inl ⟨_,_,body,by dsimp only; rw [ite_eq_right stop]; exact ⟨rfl,rfl⟩⟩
  | advance body go _ ih =>
    constructor
    · rw [unroll]
      exact .inl ⟨_,_,body,by dsimp only; rw [ite_eq_left go]; exact ih.2⟩
    · exact .inl ⟨_,_,body,by dsimp only; rw [ite_eq_left go]; exact ih.1⟩

theorem iterations (p : Phase) :
    Iterations (cycle δ r test stmt labels p) = Finishes δ r test stmt labels p := by
  funext prior h final out
  exact propext ⟨of_iterations,fun proof => proof.iterations.1⟩

def loop (r : Realm) (test : Evaluation) (stmt : Statement) : Phase → Labelled
  | .test => whileLoop r test stmt
  | .body => doWhileLoop r stmt test

/-- The lowered loop. -/
def loopCode (test : IR.Exp) (stmt : IR.Stmt) : Phase → IR.Labelled
  | .test => .while test stmt
  | .body => .doWhile stmt test

theorem loopCode_denote (r : Realm) (test : IR.Exp) (stmt : IR.Stmt) (p : Phase) :
    (loopCode test stmt p).denote r = breakable (loop r (test.denote r) (stmt.denote r) p) := by
  cases p <;> rfl

theorem runs_iff :
    Runs δ h (loop r test stmt p labels) final out ↔
      Finishes δ r test stmt labels p .undefined h final out := by
  change run δ _ _ _ _ ↔ _
  rw [← iterations]
  cases p
  · rw [loop,run_while];rfl
  · rw [loop,run_doWhile];rfl

/-- A chain of labelled statements consumes only breaks addressed to
that chain. The BreakableStatement handles an unlabelled break. -/
theorem labelled_iff (e : IR.Exp) (s : ScriptBody) :
    Runs δ h ((wrapLabels labels (loopBody (loopCode e s.code p) s.variables)).run r) final out ↔
      ∃ raw, Finishes δ r (e.denote r) (s.run r) labels p .undefined h final raw ∧
        out = raw.map (normalize labels) := by
  exact (labelled_execution (loopCode_denote r e s.code p) labels).trans
    (exists_congr fun _ => and_congr_left fun _ => runs_iff)

end Ecma262.Runtime.WhileAudit
