module

public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Shape

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionBody
open Grammar ScriptSyntax LoopAudit
open StatementAudit.Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {k : NT} {ctx : Context} {x : Node} {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
    {path : List Nat} {tail : Bool} {program : ScriptBody}

/-- FunctionStatementList takes the StatementList's top-level declaration
scope. FunctionBody and the three additional wrappers forward that scope.
A returned expression contributes no declarations to its enclosing body. -/
structure Compiled (ctx : Context) (x : Node) (path : List Nat) (tail : Bool)
    (program : ScriptBody) : Prop where
  translated : compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.body program)
  lexical : lexicallyDeclaredNames x = .ok (program.lexical.map LexicalName.name)
  variables : varDeclaredNames x = .ok (program.variables.flatMap IR.VarDecl.names)
  topLexical : topLevelLexicallyDeclaredNames x = .ok (program.lexical.map LexicalName.name)
  topVariables : topLevelVarDeclaredNames x = .ok (program.variables.flatMap IR.VarDecl.names)
  freeBreak : program.freeBreak = false
  freeContinue : program.freeContinue = false
  usingDecl : program.usingDecl = false
  lexicalEmpty : program.lexical = []
  variablesEmpty : program.variables = []

theorem Compiled.namesValid (done : Compiled ctx x path tail program) :
    program.namesValid = true := by
  rw [ScriptBody.namesValid,done.lexicalEmpty,done.variablesEmpty]
  rfl

def Expressions (ctx : Context) (x : Node) :=
  ∀ y, Below x y → Input ctx .Expression y → Typed ctx y

theorem ordinary_compiled (p : Input ctx .FunctionBody x)
    (shape : Shape x) (expr : Expressions ctx x) (path : List Nat) (tail : Bool) :
    ∃ program, Compiled ctx x path tail program := by
  cases shape with
  | empty =>
    exact ⟨{code := .empty},rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | bare d =>
    exact ⟨_,d.compile_bare,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | value d ts ρ xs =>
    have ready := expr _ (d.below _) (d.expression p)
    obtain ⟨e,done,_⟩ := ready (Spine.exprPath path) tail
    exact ⟨_,d.compile_value done,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

  | @series ts us ρ σ y test _ =>
    obtain ⟨runs,done⟩ := Series.compiled p test expr path tail
    obtain ⟨lex,vars,usingDecl,brk,cont,_⟩ := Series.list_fields runs
    have scopes := Series.scope (ts := ts) (ρ := ρ) (us := us) (σ := σ) test
    refine ⟨_,done,?_,?_,?_,?_,brk,cont,usingDecl,lex,vars⟩
    all_goals
      simp only [lexicallyDeclaredNames,varDeclaredNames,topLevelLexicallyDeclaredNames,
        topLevelVarDeclaredNames,scopes,lex,vars]
      rfl

theorem wrapped_compiled (m : k ∈ wrappers) (h : Compiled ctx (.production .FunctionBody ts ρ xs)
    (0::path) false program) {us : Grammar.Stream} {σ : Env} :
    Compiled ctx (.production k us σ [.production .FunctionBody ts ρ xs]) path tail program := by
  refine ⟨compile_wrapper m h.translated,?_,?_,?_,?_,h.freeBreak,h.freeContinue,
    h.usingDecl,h.lexicalEmpty,h.variablesEmpty⟩
  all_goals
    simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;>
      first | exact h.lexical | exact h.variables | exact h.topLexical | exact h.topVariables

theorem compiled (p : Input ctx k x) (kind : k ∈ kinds) (test : simple x = true)
    (expr : Expressions ctx x) (path : List Nat) (tail : Bool) :
    ∃ program, Compiled ctx x path tail program := by
  obtain ⟨ts,ρ,xs,rfl⟩ := p.shape
  change k ∈ .FunctionBody :: wrappers at kind
  rcases List.mem_cons.mp kind with rfl|m
  · exact ordinary_compiled p (ordinary_iff.mp test) expr path tail
  · obtain ⟨us,σ,ys,rfl,shape⟩ := simple_wrapped m test
    have input := sub p (List.mem_append_right _ m) (.head _)
    have pos : Within (.production k ts ρ [.production .FunctionBody us σ ys])
        (.production .FunctionBody us σ ys) := ⟨[0],rfl⟩
    obtain ⟨_,done⟩ := ordinary_compiled input shape
      (fun y below => expr y (pos.below below)) (0::path) false
    exact ⟨_,wrapped_compiled m done⟩

/-- The common interface consumed by function expressions, hoistable
declarations and arrows with braces. -/
theorem supported (p : Input ctx k x) (kind : k ∈ kinds) (test : simple x = true)
    (expr : Expressions ctx x) (path : List Nat) (tail : Bool) :
    ∃ program : ScriptBody,
      compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.body program) ∧
      lexicallyDeclaredNames x = .ok (program.lexical.map LexicalName.name) ∧
      varDeclaredNames x = .ok (program.variables.flatMap IR.VarDecl.names) ∧
      program.freeBreak = false ∧ program.freeContinue = false := by
  obtain ⟨_,done⟩ := compiled p kind test expr path tail
  exact ⟨_,done.translated,done.lexical,done.variables,done.freeBreak,done.freeContinue⟩

end Ecma262.Runtime.ExpressionCoverage.FunctionBody
