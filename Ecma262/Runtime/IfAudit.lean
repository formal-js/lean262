module

public import Ecma262.Runtime.IfAudit.Compiler
public import Ecma262.Runtime.IfAudit.Rules

@[expose] public section

namespace Ecma262.Runtime.IfAudit
open ReferenceRecords Grammar ScriptSyntax
open LoopAudit (compile)

variable {δ : Dispatch} {r : Realm} {expr : Evaluation} {yes : Statement} {no : Option Statement}
    {h final : Heap} {out : Outcome Completion} {cfg source : Config} {opts : Options}
    {path : List Nat} {tail : Bool} {ts : Stream} {params : List Argument}
    {f : Phrase} {test : Syntax.Expr} {first : ScriptBody} {last : Option ScriptBody}

theorem run_assemble :
    run δ ((assemble test first last).run r) =
      execute δ r (test.eval r) (first.run r) (last.map (·.run r)) := by
  rw [←run_if]
  cases last <;> rfl

/-- A parsed IfStatement is compiled at its real path and position.
The only translation premises are the child results and the local
static-semantics checks. Either direction of the finite execution
relation includes abrupt completions. -/
theorem parsed_execution (d : Parse source .IfStatement params ts)
    (shape : (root d).children = f.nodes)
    (allowed : Admitted source (bindArgs source (fun _ => false) params) [] f)
    (legal : f.legal cfg = true)
    (children : Children r opts cfg tail path f test first last) :
    ∃ program, compile r opts (root d) path cfg tail = .ok (.body program) ∧
      run δ (program.run r) = execute δ r (test.eval r) ((f.yes.body first).run r)
        ((alternative f last).map (·.run r)) := by
  cases d with
  | call _ _ _ _ more =>
    cases more
    simp only [root,Node.children] at shape ⊢
    rw [shape,compiled allowed legal children]
    exact ⟨_,rfl,run_assemble⟩

theorem parsed_error (d : Parse source .IfStatement params ts)
    (shape : (root d).children = f.nodes)
    (bad : f.legal {cfg with annexB := cfg.annexB || r.browser} = false) :
    compile r opts (root d) path cfg tail = .error .syntaxError := by
  cases d with
  | call _ _ _ _ more =>
    cases more
    simp only [root,Node.children] at shape ⊢
    rw [shape,rejected bad]

theorem one_statement (stmt : Statement) : run δ (sequence [stmt]) = run δ stmt := by
  simp only [sequence,List.forIn_cons,Bind.bind,Program.bind_assoc]
  rw [run_bind]
  conv => rhs; rw [←ArgumentAudit.followed_done (run δ stmt)]
  congr 1
  funext c
  cases c <;> exact run_done _

/-- Evaluation of an Annex B function arm enters a fresh declarative
environment, instantiates the declaration there, and transfers the
binding only if its particular source position was activated. The
lexical cleanup follows the same rules as for an explicit block. -/
def synthetic (δ : Dispatch) (r : Realm) (path : List Nat) (n : JSString)
    (make : EnvId → Option PrivateEnv → Program ObjectId) : Effect Completion :=
  fun h final out => ∃ ctx, h.contexts.head? = some ctx ∧
    (followed (LoopAudit.allocateEnv ctx.lexical) fun env =>
      followed (run δ (blockDeclarationInstantiation env [.function n make] true)) fun _ =>
        LoopAudit.scope δ r env (some (await r)) (transfer δ path n)) h final out

theorem run_synthetic (n : JSString) (make : IR.FunctionDecl) :
    run δ ((singleton {
      code := .legacyFunction path n
      variables := [.function n make]}).run r) = synthetic δ r path n make.instantiate := by
  funext h final out
  apply propext
  rw [synthetic_block]
  change Runs δ h (blockStatement r [.function n make.instantiate] [Runtime.LegacyFunctions.evaluate path n]
    true (some (await r))) final out ↔ _
  simp only [blockStatement,List.isEmpty_cons,Bool.false_eq_true,ite_false,Bool.or_true,
    Bind.bind,EnvironmentRecords.context_iff,synthetic]
  apply exists_congr
  intro ctx
  apply and_congr_right
  intro _
  change run δ _ _ _ _ ↔ _
  simp only [run_bind,LoopAudit.run_allocate,LoopAudit.run_scope,one_statement,run_transfer]

end Ecma262.Runtime.IfAudit
