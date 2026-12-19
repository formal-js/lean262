module

public import Ecma262.Runtime.WithAudit.Compiler
public import Ecma262.Runtime.WithAudit.Labelled
public import Ecma262.Runtime.WithAudit.Resolution
public import Ecma262.Runtime.FunctionExecution

@[expose] public section

namespace Ecma262.Runtime.WithAudit
open Grammar ScriptSyntax
open LoopAudit (compile)
open ReferenceRecords (run)

variable {source cfg : Config} {ts : Stream} {params : List Argument}
    {r : Realm} {opts : Options} {path : List Nat} {tail : Bool}
    {δ : Dispatch} {expr : Evaluation} {body : Statement} {h : Heap}

/-- This sufficient condition on the body allows arbitrary changes to
objects, environment records and completion values. It holds for example
for a body consisting of an empty statement or a bare break or continue. -/
theorem live_of_preserves
    (keeps : ∀ {start final out}, Runs δ start body final out →
      final.contexts = start.contexts) : ReturnsToFrame δ r expr body h := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ inside
  rw [keeps inside]
  exact ⟨_,_,rfl,rfl⟩

theorem live_done (c : Completion) : ReturnsToFrame δ r expr (.done c) h :=
  live_of_preserves (by intro _ _ _ inside; cases inside; rfl)

theorem live_abrupt (err : Abrupt) : ReturnsToFrame δ r expr (.endWith (.error err)) h :=
  live_of_preserves (by intro _ _ _ inside; cases inside; rfl)

theorem metadata (e : Syntax.Expr) (s : ScriptBody) :
    (assembled e s).variables = s.variables ∧
    (assembled e s).freeBreak = s.freeBreak ∧
    (assembled e s).freeContinue = s.freeContinue ∧
    (assembled e s).labelledRun = none := ⟨rfl,rfl,rfl,rfl⟩

/-- Generated grammar, local early errors and the actual bottom-up compiler.
Only the two nonterminal child translations are required. The expression
is not in tail position. The statement inherits its parent's tail flag. -/
theorem parsed (d : Parse source .WithStatement params ts)
    (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (tail : Bool) :
    ∃ f : Form source (bindArgs source (fun _ => false) params),
      root d = f.tree ts ∧
      (prohibited cfg f.stmt = true ↔ cfg.strict = true ∨ cfg.moduleGoal = true ∨ Chain f.stmt) ∧
      (prohibited cfg f.stmt = true →
        compile r opts (root d) path cfg tail = .error .syntaxError) ∧
      ∀ (e : Syntax.Expr) (s : ScriptBody),
        compile r opts f.expr (2 :: path) cfg false = .ok (.expr e) →
        compile r opts f.stmt (4 :: path) cfg tail = .ok (.body s) →
        prohibited cfg f.stmt = false →
        compile r opts (root d) path cfg tail = .ok (.body (assembled e s)) := by
  obtain ⟨f,tree⟩ := shape d
  have chain : isLabelledFunction f.stmt = true ↔ Chain f.stmt := by
    unfold Form.stmt
    apply body_chain d
    rw [tree]
    exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  refine ⟨f,tree,?_,?_,?_⟩
  · simp only [prohibited,Bool.or_eq_true,chain,or_assoc]
  · rw [tree]
    exact rejected f
  · intro e s expression stmt ok
    rw [tree,compiled f expression stmt,ok]
    rfl


/-- Full finite-execution correspondence with the language dispatch.
The first equivalence includes the raw stack guard on arbitrary heaps.
The second uses the draft's unconditional restoration on return to the
executing frame. The final heap and completion are both observable. -/
theorem ecma (d : Parse source .WithStatement params ts)
    {f : Form source (bindArgs source (fun _ => false) params)}
    {e : Syntax.Expr} {s : ScriptBody}
    (tree : root d = f.tree ts)
    (sloppy : cfg.strict = false) (script : cfg.moduleGoal = false) (legal : ¬ Chain f.stmt)
    (expression : compile r opts f.expr (2 :: path) cfg false = .ok (.expr e))
    (stmt : compile r opts f.stmt (4 :: path) cfg tail = .ok (.body s))
    (initial : Realm) (host : Host) (policy : Option Sort.Policy) :
    let dispatch := ecmaDispatch initial opts host policy
    ∃ compiledBody : ScriptBody,
      compile r opts (root d) path cfg tail = .ok (.body compiledBody) ∧
      compiledBody.variables = s.variables ∧
      (∀ start final out, Runs dispatch start (compiledBody.run r) final out ↔
        execution dispatch r (e.eval r) (s.run r) start final out) ∧
      ∀ start final out, ReturnsToFrame dispatch r (e.eval r) (s.run r) start →
        (Runs dispatch start (compiledBody.run r) final out ↔
          EvaluationOf dispatch r (e.eval r) (s.run r) start final out) := by
  intro dispatch
  have member : f.stmt ∈ (root d).children := by
    rw [tree]
    exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have good : isLabelledFunction f.stmt = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    exact legal ((body_chain d member).mp bad)
  refine ⟨assembled e s,?_,rfl,?_,?_⟩
  · rw [tree,compiled f expression stmt]
    simp [prohibited,sloppy,script,good]
  · intro start final out
    change run dispatch (withStatement r (e.eval r) (s.run r)) _ _ _ ↔ _
    rw [run_with]
  · exact fun _ _ _ live => evaluation_iff live

end Ecma262.Runtime.WithAudit
