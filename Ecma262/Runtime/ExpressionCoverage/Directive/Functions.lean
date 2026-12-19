module

public import Ecma262.Runtime.ExpressionCoverage.Directive.Base
public import Ecma262.Runtime.ExpressionCoverage.Directive.Body
public import Ecma262.Runtime.ExpressionCoverage.Directive.Functions.Actual

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Directive
open Grammar SourceCode AnnexC StrictMode
open Functions (Form)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {k : NT} {x n : Node} {d : Form} {src : Source} {addr : List Nat}

def functionBody (x : Node) : Bool :=
  x.symbol.any Functions.kinds.contains && x.children.reverse[1]?.any body

theorem functionBody_iff (d : Form) : functionBody d.node = true ↔ body d.body = true := by
  obtain ⟨tag,_,pos⟩ := Functions.Returns.positions d
  simp [functionBody,tag,pos]

theorem functionBody_old (h : ParameterOperands.functionBody x = true) :
    functionBody x = true := by
  obtain ⟨tag,yes⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨tag,?_⟩
  cases pos : x.children.reverse[1]? with
  | none => rw [pos] at yes; contradiction
  | some y => rw [pos] at yes; exact old yes

theorem function_enters (yes : hasUseStrictDirective d.body = true) :
    Enters d.node d.parameters ∧ Enters d.node d.body := by
  have mem : d.parameters ∈ d.node.children := by
    simp [Form.node,Form.args,Node.children]
  obtain ⟨params,code⟩ := directive_children yes
  exact ⟨enters_child mem params,enters_child (FunctionBody.Expression.member d) code⟩

/-- The directive governs parameters and the whole body, including
statements before the directive within the prologue. Tail positions
are still those chosen by the compiler for this particular kind. -/
theorem functions (p : Input ctx k x) (s : Supply ctx x) (yes : functionBody x = true) :
    Functions.Operands ctx x := by
  intro d eq good static path
  subst x
  have test := (functionBody_iff d).mp yes
  cases on : hasUseStrictDirective d.body with
  | false =>
    have simple := (ParameterOperands.functionBody_iff d).mpr (off test on)
    exact ParameterOperands.functions p s.toSupply simple d rfl good static path
  | true =>
    obtain ⟨params,code⟩ := function_enters on
    constructor
    · rw [function_inner d on ctx]
      exact ParameterOperands.layout (innerSupply s params) good.1 (.self _)
        (input s p.valid params (k := .FormalParameters) rfl).valid (0::path)
    · have site := input s p.valid code (k := FunctionBody.Expression.bodyKind d) rfl
      obtain ⟨program,done⟩ := compiled site (FunctionBody.Expression.body_kind d) test
        (FunctionBody.Expressions.of_smaller (s.inner _ code) (.self _))
        (1::path) (d.bodyTail ctx.cfg)
      unfold Functions.Body
      rw [function_inner d on ctx]
      exact ⟨program,done.translated,done.lexical,done.variables,done.freeBreak,done.freeContinue⟩

theorem function_loose (p : Input ctx k x) (m : k ∈ Functions.kinds)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (loose : ctx.cfg.strict = false)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (checked : checkFunction ctx.cfg x = .ok ())
    (s : Supply ctx x) (yes : functionBody x = true) : Typed ctx x := by
  obtain ⟨d,rfl,good⟩ := Functions.shape p m
  have test := (functionBody_iff d).mp yes
  cases on : hasUseStrictDirective d.body with
  | false =>
    exact ParameterOperands.function_loose p m ok found loose aligned checked s.toSupply
      ((ParameterOperands.functionBody_iff d).mpr (off test on))
  | true =>
    obtain ⟨scope,labels⟩ := checks test (d.inner ctx.cfg)
    have static : Functions.Static ctx d := ⟨checked,scope,labels⟩
    intro path tail
    obtain ⟨params,program,code,lex,vars,brk,cont⟩ := functions p s yes d rfl good static path
    have children : Functions.Inputs ctx path d program :=
      ⟨actual_parameters ok found aligned good on params,code,lex,vars,brk,cont⟩
    exact ⟨_,Functions.compile good p.valid static children tail,Functions.metadata _ _ _⟩

end Ecma262.Runtime.ExpressionCoverage.Directive
