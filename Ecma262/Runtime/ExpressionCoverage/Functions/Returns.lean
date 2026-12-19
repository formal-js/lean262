module

public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series.Arrow
public import Ecma262.Runtime.ExpressionCoverage.Functions.Plain
public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Definitions
public import Ecma262.Runtime.ExpressionCoverage.Core

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Functions.Returns
open Grammar SourceCode AnnexC StrictMode

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {k : NT} {x n : Node} {src : Source} {addr : List Nat}

/-- Identifier lists with no patterns or defaults, followed by a body
whose direct statements all satisfy the syntax test. The test is
independent of the function's name and of async and generator flags. -/
def simple (x : Node) : Bool :=
  x.symbol.any kinds.contains &&
    x.children.reverse[4]?.any (fun params =>
      !params.contains .BindingPattern && !params.contains .Initializer) &&
    x.children.reverse[1]?.any FunctionBody.simple

/-- For use without an induction hypothesis on smaller expressions. -/
def plain (x : Node) := simple x && x.children.reverse[1]?.any core

theorem positions (d : Form) : d.node.symbol.any kinds.contains = true ∧
    d.node.children.reverse[4]? = some d.parameters ∧ d.node.children.reverse[1]? = some d.body := by
  rcases d with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩ <;> exact ⟨rfl,rfl,rfl⟩

theorem simple_iff (d : Form) :
    simple d.node = true ↔ d.parameters.contains .BindingPattern = false ∧
      d.parameters.contains .Initializer = false ∧ FunctionBody.simple d.body = true := by
  obtain ⟨h,p,b⟩ := positions d
  simp [simple,h,p,b,and_assoc]

theorem plain_iff (d : Form) :
    plain d.node = true ↔ simple d.node = true ∧ core d.body = true := by
  simp only [plain,(positions d).2.2,Option.any_some,Bool.and_eq_true_iff]

theorem operands (p : Input ctx k x) (yes : simple x = true)
    (expr : ∀ d : Form, x = d.node → FunctionBody.Expressions ctx d.body) :
    Operands ctx x := by
  intro d eq _ _ path
  subst x
  obtain ⟨pat,init,test⟩ := (simple_iff d).mp yes
  have kind : k = d.kind := Option.some.inj p.tag.symm
  subst k
  exact ⟨StatementAudit.Hoistable.tree_operands init pat,
    FunctionBody.Expression.body p test (expr d rfl) path⟩

/-- The simple body cannot establish a new strict directive. The
enclosing query records the mode of the expression, and the actual
function compiler chooses the tail flag for the returned operand. -/
theorem typed_inductive (p : Input ctx k x) (m : k ∈ kinds)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (ih : Smaller ctx x) (yes : simple x = true) : Typed ctx x := by
  apply typed_script p m ok found query aligned
  apply operands p yes
  rintro d rfl
  exact FunctionBody.Expressions.of_smaller ih (child (FunctionBody.Expression.member d)).position

theorem typed_plain (p : Input ctx k x) (m : k ∈ kinds)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (yes : plain x = true) : Typed ctx x := by
  apply typed_script p m ok found query aligned
  apply operands p (Bool.and_eq_true_iff.mp yes).1
  rintro d rfl y below sub
  exact core_typed ((plain_iff d).mp yes).2 below.position (by decide) (by decide) sub


private theorem ordinary_valid (yes : FunctionBody.ordinary x = true) (cfg : Config) :
    checkScope x = .ok () ∧ validLabelsFor cfg x = true := by
  cases FunctionBody.ordinary_iff.mp yes with
  | series test _ => exact FunctionBody.Series.checks test cfg
  | _ => exact ⟨rfl,rfl⟩

/-- The supported statements introduce no declarations or label
targets in the enclosing function scope. -/
theorem checks (yes : FunctionBody.simple x = true) (cfg : Config) :
    checkScope x = .ok () ∧ validLabelsFor cfg x = true := by
  unfold FunctionBody.simple at yes
  split at yes
  all_goals
    first
    | exact ordinary_valid yes cfg
    | apply And.symm
      refine FunctionBody.Series.forward ?_ ?_ (ordinary_valid yes cfg)
      · cases FunctionBody.ordinary_iff.mp yes <;> rfl
      · intro check labels; exact Bool.or_false _

/-- Standalone entry point for a generated expression with no formal
parameters. It needs the definition's own early check but no enclosing
Script or source address. -/
theorem typed_empty_params (p : Input ctx k x) (m : k ∈ kinds)
    (check : checkFunction ctx.cfg x = .ok ())
    (empty : x.children.reverse[4]?.map Node.children = some [])
    (yes : plain x = true) : Typed ctx x := by
  apply typed p m
  intro d eq _
  subst x
  have kind : k = d.kind := Option.some.inj p.tag.symm
  subst k
  obtain ⟨test,safe⟩ := (plain_iff d).mp yes
  have body := ((simple_iff d).mp test).2.2
  have expr : FunctionBody.Expressions ctx d.body :=
    fun _ below sub => core_typed safe below.position (by decide) (by decide) sub
  obtain ⟨scope,labels⟩ := checks body (d.inner ctx.cfg)
  refine ⟨⟨check,scope,labels⟩,fun path => ?_⟩
  obtain ⟨program,code,lex,vars,brk,cont⟩ := FunctionBody.Expression.body p body expr path
  refine ⟨program,?_,code,lex,vars,brk,cont⟩
  rw [(positions d).2.1,Option.map_some] at empty
  have done : d.params.children = [] := Option.some.inj empty
  unfold Form.parameters ParameterAudit.Frame.node
  rw [done]
  trivial

end Ecma262.Runtime.ExpressionCoverage.Functions.Returns
