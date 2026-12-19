module

public import Ecma262.Runtime.LoopAudit.Labels

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LoopAudit
open Grammar ScriptSyntax ReferenceRecords
open StatementErrors (direct checkLexical)

variable {δ : Dispatch} {r : Realm} {cfg source : Config} {opts : Options}
    {path : List Nat} {tail : Bool} {ns : List Node} {ts : Stream} {ρ : Env}
    {nt : NT} {ps : List Piece} {params : List Argument} {h final : Heap}
    {body header : Node} {out : Outcome Completion}

private theorem noInitializer (kind : StandardLoop nt) (d : Parse source nt params ts) :
    direct (root d) .Initializer = none := by
  apply List.find?_eq_none.mpr
  intro n mem eq
  have tag : Slot.call .Initializer ∈ (root d).children.map slot := by
    apply List.mem_map.mpr
    refine ⟨n,mem,?_⟩
    cases n <;> simp [Node.symbol] at eq <;> simp [slot,eq]
  rcases kind with rfl|rfl|rfl
  · rw [while_shape] at tag
    simp [whileSlots] at tag
  · rw [do_shape] at tag
    simp [doSlots] at tag
  · obtain ⟨head,check,inc,shape⟩ := for_shape d
    rw [shape] at tag
    rcases head with (_|_)|_|_ <;> cases check <;> cases inc <;>
      simp [forSlots,Header.slots,optionalExpr,tailSlots] at tag

/-- The Annex B initializer exemption cannot bypass IsLabelledFunction
on any of the three standard loops, including a classic for with an
initializer expression containing further Initializer descendants. -/
theorem labelled_function_error (kind : StandardLoop nt) (d : Parse source nt params ts)
    (found : direct (root d) .Statement = some body)
    (bad : isLabelledFunction body = true) :
    compile r opts (root d) path cfg tail = .error .syntaxError := by
  have absent := noInitializer kind d
  cases d with
  | call _ _ _ _ next =>
    cases next
    apply compile_error kind
    all_goals
      rcases kind with rfl|rfl|rfl
      all_goals
        simp only [root,List.append_nil] at absent found
        simp [accepted,validStatementNode,StatementErrors.checkIteration,
          Node.symbol,found,absent,bad]
        rfl

theorem lexical_conflict_error (d : Parse source .ForStatement params ts)
    (stmt : direct (root d) .Statement = some body)
    (decl : direct (root d) .LexicalDeclaration = some header)
    (legal : checkLexical header = .ok ())
    (bound : boundNames header = .ok names) (vars : varDeclaredNames body = .ok varNames)
    (conflict : ∃ n, n ∈ names ∧ n ∈ varNames) :
    compile r opts (root d) path cfg tail = .error .syntaxError := by
  have absent := noInitializer (.inr (.inr rfl)) d
  have clash : names.any varNames.contains = true := by simpa using conflict
  cases d with
  | call _ _ _ _ next =>
    cases next
    apply compile_error (.inr (.inr rfl))
    simp only [root,List.append_nil] at absent stmt decl
    cases flag : isLabelledFunction body <;>
      simp [accepted,validStatementNode,StatementErrors.checkIteration,Node.symbol,stmt,
        absent,flag,decl,legal,bound,vars] <;> try rfl
    simp only [Bind.bind,Except.bind,clash,ite_true]
    rfl

/-- For a destructuring declaration with no bound names, the compiler
need not recover a const flag from a nonexistent first binding.
Both flags give the same program, including the lexical scope. -/
theorem empty_pattern (decls stmt : Statement) (test inc : Option Evaluation)
    (labels : List JSString) (w : Option AwaitOp) :
    forLoop r (.lexical false [] decls) test inc stmt labels w =
    forLoop r (.lexical true [] decls) test inc stmt labels w := rfl

def execution (δ : Dispatch) (r : Realm) (init : ForInit) (test inc : Option Evaluation)
    (body : Statement) (labels : List JSString) (w : Option AwaitOp) : Effect Completion :=
  match init with
  | .expression none => forExecution δ r test inc body [] labels
  | .expression (some e) =>
    followed (evaluateValue δ r e) fun _ => forExecution δ r test inc body [] labels
  | .variables decls => start δ decls (forExecution δ r test inc body [] labels)
  | .lexical constant names decls => lexical δ r constant names decls test inc body labels w

theorem run_for (init : ForInit) (test inc : Option Evaluation) (body : Statement)
    (labels : List JSString) (w : Option AwaitOp) :
    run δ (forLoop r init test inc body labels w) = execution δ r init test inc body labels w := by
  rcases init with (_|_)|_|_
  · exact run_expression none
  · exact run_expression (some _)
  · exact run_variables
  · exact run_lexical _

/-- The enclosing labels may be any length. An exiting break is
converted after the loop's own cleanup. -/
def labelledResult (labels : List JSString) (loop : Effect Completion) : Effect Completion :=
  fun h final out => ∃ answer, loop h final answer ∧ out = answer.map (normalize labels)

def wrapLabels (labels : List JSString) (s : ScriptBody) : ScriptBody :=
  labels.foldr (fun name s => s.withLabel name) s

theorem classic_execution (head : Initial) (test inc : Option Syntax.Expr) (s : ScriptBody)
    (labels : List JSString) :
    run δ ((wrapLabels labels (classic cfg head test inc s)).run r) =
      labelledResult labels (execution δ r ((head.init cfg).denote r)
        (test.map (·.eval r)) (inc.map (·.eval r)) (s.run r) labels (some (await r))) := by
  funext h final out
  rw [←run_for]
  have loop : (IR.Labelled.for (head.init cfg) (test.map (·.code)) (inc.map (·.code)) s.code).denote r =
      breakable (fun labels => forLoop r ((head.init cfg).denote r) (test.map (·.eval r))
        (inc.map (·.eval r)) (s.run r) labels (some (await r))) := by
    cases test <;> cases inc <;> rfl
  exact propext (labelled_execution loop labels)

theorem while_execution (test : IR.Exp) (s : ScriptBody) (labels : List JSString) :
    run δ ((wrapLabels labels (loopBody (.while test s.code) s.variables)).run r) =
      labelledResult labels (Iterations (whileStep δ r (test.denote r) (s.run r) labels) .undefined) := by
  funext h final out
  rw [←run_while]
  exact propext (labelled_execution rfl labels)

theorem do_execution (test : IR.Exp) (s : ScriptBody) (labels : List JSString) :
    run δ ((wrapLabels labels (loopBody (.doWhile s.code test) s.variables)).run r) =
      labelledResult labels (Iterations (doStep δ r (s.run r) (test.denote r) labels) .undefined) := by
  funext h final out
  rw [←run_doWhile]
  exact propext (labelled_execution rfl labels)

end Ecma262.Runtime.LoopAudit
