module

public import Ecma262.Runtime.ExpressionCoverage.ParameterOperands.Layout
public import Ecma262.Runtime.ExpressionCoverage.Weak.Functions

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.ParameterOperands
open Grammar SourceCode AnnexC StrictMode
open Functions (Form)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {ctx : Context} {k : NT} {x n : Node} {d : Form} {src : Source} {addr : List Nat}

/-- Only the body is restricted. All four expression kinds can have
parameter defaults, rest parameters and nested binding patterns. -/
def functionBody (x : Node) : Bool :=
  x.symbol.any Functions.kinds.contains && x.children.reverse[1]?.any FunctionBody.simple

theorem functionBody_iff (d : Form) :
    functionBody d.node = true ↔ FunctionBody.simple d.body = true := by
  obtain ⟨tag,_,pos⟩ := Functions.Returns.positions d
  simp [functionBody,tag,pos]

theorem functionBody_of_simple (h : Functions.Returns.simple x = true) : functionBody x = true :=
  Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1,
    (Bool.and_eq_true_iff.mp h).2⟩

private theorem parameter_valid (valid : Valid ctx d.node) (test : FunctionBody.simple d.body = true) :
    Valid ctx d.parameters := by
  have mem : d.parameters ∈ d.node.children := by
    simp [Form.node,Form.args,Node.children]
  have fresh : d.args.any (fun n => n.symbol.any isBody && hasUseStrictDirective n) = false := by
    have no := FunctionBody.noDirective test
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩
    all_goals simp [Form.args,Form.name,Form.parameters,ParameterAudit.Frame.node,no,Node.symbol,Option.any,isBody]
  have equal : mode ctx.cfg.strict d.node = ctx.cfg.strict ∧ pendingArrow d.node d.parameters = false := by
    unfold Form.node Form.kind Functions.goal
    cases d.async <;> cases d.generator <;> cases ctx.cfg.strict <;> exact ⟨rfl,rfl⟩
  have off : entersStrictFunction d.node d.parameters = false := by
    change (functionCode d.kind .FormalParameters &&
      d.args.any (fun n => n.symbol.any isBody && hasUseStrictDirective n)) = false
    rw [fresh,Bool.and_false]
  exact valid.child mem (by intro rest; simp [equal.1,equal.2,childStrict,off])

theorem functions (p : Input ctx k x) (s : Supply ctx x) (yes : functionBody x = true) :
    Functions.Operands ctx x := by
  intro d eq good _ path
  subst x
  have test := (functionBody_iff d).mp yes
  have kind : k = d.kind := Option.some.inj p.tag.symm
  subst k
  have same : d.inner ctx.cfg = ctx.cfg := by simp [Form.inner,FunctionBody.noDirective test]
  constructor
  · rw [same]
    exact layout s good.1 ⟨_,Functions.param_occurrence d⟩ (parameter_valid p.valid test) (0::path)
  · exact FunctionBody.Expression.body p test (FunctionBody.Expressions.of_smaller s.smaller
      (ExpressionCoverage.child (FunctionBody.Expression.member d)).position) path

theorem function_loose (p : Input ctx k x) (m : k ∈ Functions.kinds)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (loose : ctx.cfg.strict = false)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (checked : checkFunction ctx.cfg x = .ok ())
    (s : Supply ctx x) (yes : functionBody x = true) : Typed ctx x := by
  apply Functions.typed p m
  intro d eq good
  subst x
  have simple := (functionBody_iff d).mp yes
  obtain ⟨scope,labels⟩ := Functions.Returns.checks simple (d.inner ctx.cfg)
  have static : Functions.Static ctx d := ⟨checked,scope,labels⟩
  refine ⟨static,fun path => ?_⟩
  obtain ⟨params,program,body,lex,vars,brk,cont⟩ := functions p s yes d rfl good static path
  have pos : Within n d.parameters := ⟨_,occurrence_append found (Functions.param_occurrence d)⟩
  have same : (d.inner ctx.cfg).strict = false := by
    simp [Form.inner,loose,FunctionBody.noDirective simple]
  have mod : (d.inner ctx.cfg).moduleGoal = false := by rw [aligned]; rfl
  exact ⟨program,Weak.for_layout ok same mod good.1 (by decide) pos
    (Functions.parameter_names static) params,body,lex,vars,brk,cont⟩

end Ecma262.Runtime.ExpressionCoverage.ParameterOperands
