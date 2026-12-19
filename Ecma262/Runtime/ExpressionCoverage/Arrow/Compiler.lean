module

public import Ecma262.Runtime.ExpressionCoverage.Arrow.Static

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Arrow
open Grammar SourceCode ScriptSyntax ArrowAudit LoopAudit
open ParameterAudit (Frame)
open StatementAudit.Bindings (Retained)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {ctx : Context} {k : NT} {x head params body : Node}
    {path : List Nat} {ts es l u : Stream} {ρ σ : Env} {f : Frame}
    {cfg : Config} {code : ScriptBody} {async : Bool}

/-- Only the actual function body remains on the block side. Both the
variable and lexical declarations come from the compiled statement list.
Name validity will follow from the source check. -/
structure Block (ctx : Context) (cfg : Config) (path : List Nat) (async : Bool)
    (block : Node) (code : ScriptBody) : Prop where
  compiled : compile ctx.realm ctx.opts block (1::1::path) cfg (cfg.strict && !async) =
    .ok (.body code)
  lexical : lexicallyDeclaredNames block = .ok (code.lexical.map LexicalName.name)
  variables : varDeclaredNames block = .ok (code.variables.flatMap IR.VarDecl.names)
  noBreak : code.freeBreak = false
  noContinue : code.freeContinue = false

structure Children (ctx : Context) (x : Node) : Prop where
  header : ∀ k head params body, Shape k x head params body → ∀ path,
    ParameterAudit.inputs ctx.realm ctx.opts (inner ctx.cfg body) (0::path) head
  concise : ∀ k head params ts ρ es σ f,
    Shape k x head params (expression (k == .AsyncArrowFunction) ts ρ es σ f) →
    Input ctx .AssignmentExpression (f.node .AssignmentExpression) → Typed ctx (f.node .AssignmentExpression)
  braces : ∀ k head params ts ρ l f u,
    Shape k x head params (block (k == .AsyncArrowFunction) ts ρ l f u) →
    Retained ctx.grammar (blockGoal (k == .AsyncArrowFunction)) (f.node (blockGoal (k == .AsyncArrowFunction))) →
    ∀ path, ∃ code, Block ctx (inner ctx.cfg (block (k == .AsyncArrowFunction) ts ρ l f u))
      path (k == .AsyncArrowFunction) (f.node (blockGoal (k == .AsyncArrowFunction))) code

def Ready (ctx : Context) (x : Node) := Static ctx x ∧ Children ctx x

structure Compiled (ctx : Context) (path : List Nat) (body : Node) (code : ScriptBody) : Prop where
  translated : translateBody ctx.realm (inner ctx.cfg body) ctx.opts body (1::path) = .ok (.body code)
  lexical : lexicallyDeclaredNames body = .ok (code.lexical.map LexicalName.name)
  variables : varDeclaredNames body = .ok (code.variables.flatMap IR.VarDecl.names)
  noBreak : code.freeBreak = false
  noContinue : code.freeContinue = false

theorem inner_expression (cfg : Config) (async : Bool) (ts : Stream) (ρ : Env) (es : Stream)
    (σ : Env) (f : Frame) : inner cfg (expression async ts ρ es σ f) = cfg := by
  unfold inner
  rw [(expression_scopes _ _ _ _ _ _).1, Bool.false_or]

theorem body_compiled (p : Input ctx k x) (form : Shape k x head params body)
    (children : Children ctx x) (path : List Nat) : ∃ code, Compiled ctx path body code := by
  have done := (form.complete p.valid.complete).2.2
  cases form.bodyForm with
  | expr f _ _ _ =>
    have typed := children.concise _ _ _ _ _ _ _ _ form (generatedExpr p form)
    obtain ⟨e,sub,_⟩ := typed (0::0::1::path) (ctx.cfg.strict && !(k == .AsyncArrowFunction))
    refine ⟨returning e,expression_compiles done ?_,?_,?_,rfl,rfl⟩
    · erw [inner_expression]; exact sub
    · cases k == .AsyncArrowFunction <;> rfl
    · cases k == .AsyncArrowFunction <;> rfl
  | block f _ _ =>
    obtain ⟨code,h⟩ := children.braces _ _ _ _ _ _ _ _ form (generatedBlock p form) path
    refine ⟨code,block_compiles done h.compiled,?_,?_,h.noBreak,h.noContinue⟩
    · have lex := h.lexical
      cases q : k == .AsyncArrowFunction <;> rw [q] at lex <;> exact lex
    · have vars := h.variables
      cases q : k == .AsyncArrowFunction <;> rw [q] at vars <;> exact vars

theorem compiler (p : Input ctx k x) (form : Shape k x head params body)
    (ready : Ready ctx x) (path : List Nat) (tail : Bool) :
    compile ctx.realm ctx.opts x path ctx.cfg tail =
      .ok (.expr (arrowExpression (syntaxOf ctx.cfg path k x params body))) := by
  obtain ⟨stat,children⟩ := ready
  obtain ⟨ps,header⟩ := form.header p.valid.complete (children.header _ _ _ _ form path)
  obtain ⟨code,compiled⟩ := body_compiled p form children path
  obtain ⟨labels,scope⟩ := stat.bodies _ _ _ _ form
  have names := (FunctionDefinitionAudit.body_names compiled.lexical compiled.variables).mp scope
  have applied := form.agree p.valid.complete labels header compiled.translated compiled.lexical
    compiled.noBreak compiled.noContinue names
  rw [stat.checked,translateBody,ArrowAudit.ready p.valid.complete] at applied
  simp only [Bool.not_true,Bool.false_eq_true,ite_false] at applied
  rw [compile,form.fold]
  rw [form.fold] at applied
  exact applied

theorem typed (p : Input ctx k x) (m : k ∈ kinds) (children : Ready ctx x) : Typed ctx x := by
  obtain ⟨head,params,body,form⟩ := shape p m
  intro path tail
  refine ⟨_,compiler p form children path tail,?_⟩
  cases form <;> exact ⟨rfl,rfl,rfl⟩

end Ecma262.Runtime.ExpressionCoverage.Arrow
