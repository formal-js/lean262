import Ecma262.Runtime.SyntaxCoverage
import Checks.CallAudit

namespace Checks.SyntaxCoverage
open Ecma262 Ecma262.Grammar Ecma262.Runtime
open Checks.ClassSyntax (MatchNT semi className)
open Checks.CallAudit (thisDot dot c property)
open Checks.PatternAudit (thisT thisRhs rhs)
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

def lhs : MatchNT .LeftHandSideExpression [thisT,dot,c] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [thisT,dot,c]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  prefixRule [thisT,dot,c] leaving rest
  exact thisDot (rest := rest) .done

def tok (spelling : Source) : Token := {text := spelling}
def tokens (op : Source) := [thisT,dot,c,tok op,thisT]
def opRule (op : Source) : Rule := ⟨[],[.word (op.map Fin.val)],.always⟩

def compound (op : Source) (rule : opRule op ∈ productions {} .AssignmentOperator) :
    MatchNT .AssignmentExpression (tokens op) := by
  intro ρ args rest out body next
  refine Derivation.call (part := tokens op) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by simp) ?_ rfl next
  refine lhs (rest := tok op :: thisT :: rest) ?_
  exact Derivation.call (part := [tok op]) (ts := thisT :: rest) rule
    (by simp [opRule]) (.word rfl .done) rfl (thisRhs (rest := rest) .done)

def directRule (op : Source) : Rule :=
  ⟨[],[.call .LeftHandSideExpression [.pass .Yield,.pass .Await], .word (op.map Fin.val),
    .call .AssignmentExpression [.pass .In,.pass .Yield,.pass .Await]],.always⟩

def direct (op : Source) (rule : directRule op ∈ productions {} .AssignmentExpression) :
    MatchNT .AssignmentExpression (tokens op) := by
  intro ρ args rest out body next
  refine Derivation.call (part := tokens op) (ts := rest) rule (by simp [directRule]) ?_ rfl next
  exact lhs (rest := tok op :: thisT :: rest) (.word rfl (thisRhs (rest := rest) .done))

/-- Close a genuine AssignmentExpression derivation through the outer
expression and statement productions to the Script start symbol. -/
def script {op : Source} (derivation : MatchNT .AssignmentExpression (tokens op)) :
    Parse {} .Script [] (tokens op ++ [semi]) := by
  firstRule (tokens op ++ [semi])
  refine .take ?_
  iterate 3 firstRule (tokens op ++ [semi])
  refine Derivation.call (part := tokens op ++ [semi]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  firstRule (tokens op ++ [semi])
  refine .look rfl ?_
  refine Derivation.call (part := tokens op) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := semi) rfl .done)
  exact derivation (rest := [semi]) .done

variable (r : Realm) (id : Nat)

def evaluation (work : Program Value) := scriptEvaluation r id
  {run := sequence [expressionStatement r (do return .value (← work))]}

def compiled {op : Source} (derivation : MatchNT .AssignmentExpression (tokens op))
    (work : Program Value) : Prop :=
  let d := script derivation
  SourceCode.check .script {} (root d) = .ok () ∧
    ScriptSyntax.evaluate r {} id d = .ok (evaluation r id work)

def compoundCases : List (Source × BinaryOp) :=
  [([42,61],.mul),([47,61],.div),([37,61],.rem),([43,61],.add),([45,61],.sub),
   ([60,60,61],.shl),([62,62,61],.shr),([62,62,62,61],.ushr),([38,61],.band),
   ([94,61],.bxor),([124,61],.bor),([42,42,61],.pow)]

def compoundCase (pair : Source × BinaryOp) : Prop :=
  ∃ rule, compiled r id (compound pair.1 rule)
    (compoundAssign r (property r false) false pair.2 (rhs.eval r))

local macro "generatedRule" : tactic =>
  `(tactic| repeat first | exact List.Mem.head _ | apply List.Mem.tail)

theorem compound_scripts : ∀ pair ∈ compoundCases, compoundCase r id pair := by
  repeat' first
    | exact (List.forall_mem_nil _)
    | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    | exact ⟨by generatedRule,rfl,rfl⟩

def logicalCases : List (Source × Logical) :=
  [([38,38,61],.and),([124,124,61],.or),([63,63,61],.coalesce)]

def logicalCase (pair : Source × Logical) : Prop :=
  ∃ rule, compiled r id (direct pair.1 rule)
    (logicalAssign r (property r false) none pair.2 (rhs.rhs r))

theorem logical_scripts : ∀ pair ∈ logicalCases, logicalCase r id pair := by
  repeat' first
    | exact (List.forall_mem_nil _)
    | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    | exact ⟨by generatedRule,rfl,rfl⟩

theorem plain_script :
    compiled r id (direct [61] (by generatedRule))
      (assign r (property r false) false none (rhs.rhs r)) := by exact ⟨rfl,rfl⟩

theorem all_compound_rules (cfg : Config) :
    compoundCases.map (fun p => opRule p.1) = productions cfg .AssignmentOperator := rfl

theorem all_logical_rules (cfg : Config) :
    logicalCases.map (fun p => directRule p.1) = (productions cfg .AssignmentExpression).drop 6 := rfl

def andScript := script (direct [38,38,61] (by generatedRule))

def andProgram := evaluation r id (logicalAssign r (property r false) none .and (rhs.rhs r))
theorem compiled_and : ScriptSyntax.evaluate r {} id andScript = .ok (andProgram r id) := by rfl

def entered (h : Heap) := {h with contexts := scriptContext r id :: h.contexts}

theorem run_evaluation {δ : Dispatch} {h finish : Heap} {v : Value} (work : Program Value)
    (run : Runs δ (entered r id h) work finish (.ok v)) :
    Runs δ h (evaluation r id work) {finish with contexts := h.contexts} (.ok (.normal (some v))) := by
  apply withContext_restores δ h finish
  have one : Runs δ (entered r id h) (do return .value (← work) : Evaluation) finish
      (.ok (.value v)) := by
    apply Runs.bind_normal run
    exact .done
  have get : Runs δ (entered r id h) (evalValue r (do return .value (← work))) finish
      (.ok v) := by
    apply Runs.bind_normal one
    exact .done
  have expr : Runs δ (entered r id h) (expressionStatement r (do return .value (← work))) finish
      (.ok (.normal (some v))) := by
    apply Runs.bind_normal get
    exact .done
  have seq : Runs δ (entered r id h)
      (sequence [expressionStatement r (do return .value (← work))]) finish
      (.ok (.normal (some v))) := by
    simp only [sequence,List.forIn_cons,List.forIn_nil,bind,Program.bind_assoc]
    apply Runs.bind_normal expr
    exact .done
  unfold completed
  refine Runs.bind_normal (h' := finish) (a := Except.ok (Completion.normal (some v))) ?_ .done
  apply Runs.capture
  simp only [List.flatMap_nil,globalDeclarationInstantiation,List.forIn_nil,List.zipIdx_nil,List.reverse_nil,
    Runtime.LegacyFunctions.globalInstantiation,List.isEmpty,ite_true,bind]
  apply Runs.bind_normal seq
  exact .done

/-- The whole Script is entered. A false property value suppresses both
evaluation of the second `this` and the [[Set]] operation. -/
theorem short_circuit {δ : Dispatch} {h : Heap} {g : GlobalEnv}
    (global : h.envs r.globalEnv = some (.global g))
    (lookup : Executes δ (entered r id h)
      (.invoke g.thisValue (.get (.str className) (.object g.thisValue)))
      (entered r id h) (.ok (.boolean false))) :
    ∃ program, ScriptSyntax.evaluate r {} id andScript = .ok program ∧
      Runs δ h program h (.ok (.normal (some (.boolean false)))) := by
  refine ⟨andProgram r id,compiled_and r id,?_⟩
  apply run_evaluation r id (finish := entered r id h)
  refine .step .contexts (.step .resolve (.step .resolve ?_))
  exact .loop (.stop (.step (.readEnv global) .done)) (.step lookup .done)

/-- Conversely a true property forces the right operand and an update
through precisely the original receiver and key. -/
theorem write_back {δ : Dispatch} {h finish : Heap} {g : GlobalEnv}
    (global : h.envs r.globalEnv = some (.global g))
    (lookup : Executes δ (entered r id h)
      (.invoke g.thisValue (.get (.str className) (.object g.thisValue)))
      (entered r id h) (.ok (.boolean true)))
    (write : Executes δ (entered r id h)
      (.invoke g.thisValue (.set (.str className) (.object g.thisValue) (.object g.thisValue)))
      finish (.ok true)) :
    ∃ program, ScriptSyntax.evaluate r {} id andScript = .ok program ∧
      Runs δ h program {finish with contexts := h.contexts}
        (.ok (.normal (some (.object g.thisValue)))) := by
  refine ⟨andProgram r id,compiled_and r id,?_⟩
  apply run_evaluation r id (finish := finish)
  refine .step .contexts (.step .resolve (.step .resolve ?_))
  refine .loop (.stop (.step (.readEnv global) .done)) (.step lookup (.step .contexts
    (.step .resolve (.step .resolve ?_))))
  exact .loop (.stop (.step (.readEnv global) .done)) (.step write .done)

end Checks.SyntaxCoverage
