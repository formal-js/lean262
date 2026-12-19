module

public import Ecma262.Runtime.ExportAudit.Static
public import Ecma262.Runtime.Modules
public import Ecma262.Runtime.DeclarationAudit.Effects

@[expose] public section

namespace Ecma262.Runtime.ExportAudit
open Grammar ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def expressionBody (x : Syntax.Expr) : ScriptBody :=
  {code := .exportDefault x,lexical := [⟨syntheticDefault,false⟩]}

def translate (r : Realm) (opts : Options) (index : Nat) : Form → Syntax.Translation ScriptBody
  | .localList .. | .fromModule .. => .ok {code := .empty}
  | .direct d | .defaultDeclaration d => do
    let .body b ← translateBody r (ModuleBody.cfg r) opts d [index] | throw (.unsupported d.symbol)
    return b
  | .defaultExpression e => do
    let .expr x ← translateBody r (ModuleBody.cfg r) opts e [index] | throw (.unsupported e.symbol)
    return expressionBody x

variable {tree n : Node} {form : Form} {r : Realm} {opts : Options} {index : Nat}
  {δ : Dispatch} {h final : Heap} {out : Outcome Completion}

theorem Declaration.compile (h : Declaration n form) (r : Realm) (opts : Options) (i : Nat) :
    ModuleBody.item r i n opts = translate r opts i form := by
  cases h with
  | fromModule clause | withAttributes clause => cases clause <;> rfl
  | localList names => cases names <;> rfl
  | direct tag | defaultDeclaration tag => rcases tag with rfl|rfl <;> rfl
  | defaultExpression => rfl

theorem generated_compile (d : Parse c .ExportDeclaration args ts)
    (r : Realm) (opts : Options) (i : Nat) :
    ∃ form, Declaration (root d) form ∧ moduleSyntax (root d) = form.analyze ∧
      ModuleBody.item r i (root d) opts = translate r opts i form := by
  obtain ⟨_,decl⟩ := generated d
  exact ⟨_,decl,decl.entries,decl.compile r opts i⟩

theorem expression_compile {e : Node} {x : Syntax.Expr}
    (form : Declaration n (.defaultExpression e))
    (child : translateBody r (ModuleBody.cfg r) opts e [index] = .ok (.expr x)) :
    ModuleBody.item r index n opts = .ok (expressionBody x) ∧
    blockDecls (expressionBody x) = [.lexical [syntheticDefault] false] ∧
    moduleSyntax n = .ok (defaultSyntax syntheticDefault) := by
  rw [form.compile,form.entries,translate,child]
  exact ⟨rfl,rfl,rfl⟩

theorem default_compile {d : Node} {b : ScriptBody} {name : JSString}
    (form : Declaration n (.defaultDeclaration d))
    (bound : declarationBoundNames d = .ok [name])
    (child : translateBody r (ModuleBody.cfg r) opts d [index] = .ok (.body b)) :
    ModuleBody.item r index n opts = .ok b ∧ moduleSyntax n = .ok (defaultSyntax name) := by
  rw [form.compile,form.entries,translate,child,Form.analyze,bound]
  exact ⟨rfl,rfl⟩

theorem direct_compile {d : Node} {b : ScriptBody} {names : List JSString}
    (form : Declaration n (.direct d))
    (bound : declarationBoundNames d = .ok names)
    (child : translateBody r (ModuleBody.cfg r) opts d [index] = .ok (.body b)) :
    ModuleBody.item r index n opts = .ok b ∧ moduleSyntax n = .ok (directSyntax names) := by
  rw [form.compile,form.entries,translate,child,Form.analyze,bound]
  exact ⟨rfl,rfl⟩

open ReferenceRecords

def expressionValue (δ : Dispatch) (r : Realm) (x : Syntax.Expr) : Effect Value :=
  match x.named r with
  | some make => run δ (make (.inl (.str moduleDefault)))
  | none => evaluateValue δ r (x.eval r)

def setDefault (δ : Dispatch) (r : Realm) (v : Value) : Effect Completion := fun h final out =>
  ∃ ctx, h.contexts.head? = some ctx ∧
    followed (run δ (initializeBoundName r true syntheticDefault v ctx.lexical))
      (fun _ => success (.normal none)) h final out

/-- NamedEvaluation receives the ordinary string "default". Only after the
RHS has completed is the current lexical environment read and the distinct
synthetic binding initialized. Either abrupt result propagates. -/
theorem expression_run (x : Syntax.Expr) :
    Runs δ h ((expressionBody x).run r) final out ↔
      followed (expressionValue δ r x) (setDefault δ r) h final out := by
  have first : run δ ((x.rhs r).evaluate r (some moduleDefault)) = expressionValue δ r x := by
    rw [DeclarationAudit.run_initial]
    rw [IR.Expr.rhs_eq]
    unfold expressionValue
    cases x.named r <;> rfl
  change run δ (ModuleBody.defaultExpression r x) h final out ↔ _
  unfold ModuleBody.defaultExpression
  simp only [Bind.bind,pure,run_bind,first,run_done]
  have ctx (v : Value) : followed (run δ currentContext)
      (fun current => followed (run δ (initializeBoundName r true syntheticDefault v current.lexical))
        fun _ => success (Completion.normal none)) = setDefault δ r v := by
    let k := fun current : ExecutionContext =>
      Program.bind (initializeBoundName r true syntheticDefault v current.lexical)
        (fun _ => Program.done (Completion.normal none))
    have eq : run δ (Program.bind currentContext k) = fun before after result =>
        ∃ ctx, before.contexts.head? = some ctx ∧ run δ (k ctx) before after result := by
      funext before after result
      exact propext EnvironmentRecords.context_iff
    simp only [k,run_bind,run_done] at eq
    exact eq
  simp only [ctx]

theorem expression_abrupt {e : Abrupt} {x : Syntax.Expr}
    (failed : expressionValue δ r x h final (.error e)) :
    Runs δ h ((expressionBody x).run r) final (.error e) :=
  (expression_run x).mpr (followed_error.mpr (.inl failed))

theorem named_class (tree : ClassSyntax) (name : JSString) :
    classDeclarationEvaluation r tree (some name) = completed r (do
      let v ← classDefinitionEvaluation tree (some name) (.inl (.str name))
      let ctx ← currentContext
      initializeBoundName ctx.realm true name (.object v) ctx.lexical
      return .normal none) := by
  simp only [classDeclarationEvaluation,bindingClassDeclarationEvaluation,
    Option.getD_some,Option.isNone_some,Bool.false_eq_true,ite_false,Bind.bind,pure,
    Program.bind_assoc]
  rfl

theorem anonymous_class (tree : ClassSyntax) :
    classDeclarationEvaluation r tree none = completed r (do
      let v ← classDefinitionEvaluation tree none (.inl (.str moduleDefault))
      initializeBoundName r true syntheticDefault (.object v) (← currentContext).lexical
      return .normal none) := by
  simp only [classDeclarationEvaluation,bindingClassDeclarationEvaluation,
    Option.getD_none,Option.isNone_none,ite_true,Bind.bind,pure,
    Program.bind_assoc]
  rfl

end Ecma262.Runtime.ExportAudit
