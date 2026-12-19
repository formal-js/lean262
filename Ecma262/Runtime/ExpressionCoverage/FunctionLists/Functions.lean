module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.Compiler
public import Ecma262.Grammar.Labels.Weakening
public import Ecma262.Runtime.ExpressionCoverage.Directive.Functions

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists
open Grammar SourceCode StrictMode AnnexC
open Functions (Form)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {x n : Node} {d : Form} {k : NT} {src : Source} {addr : List Nat}

def expression (x : Node) : Bool :=
  x.symbol.any Functions.kinds.contains && x.children.reverse[1]?.any (body Nested.accepts)

theorem expression_iff (d : Form) : expression d.node = true ↔ body Nested.accepts d.body = true := by
  obtain ⟨tag,_,pos⟩ := Functions.Returns.positions d
  simp [expression,tag,pos]

theorem old_expression (h : Directive.functionBody x = true) : expression x = true := by
  obtain ⟨tag,test⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨tag,?_⟩
  cases e : x.children.reverse[1]? with
  | none => rw [e] at test; contradiction
  | some y => rw [e] at test; exact Nested.included (includes_series test)

private theorem off (valid : Valid ctx d.node) (no : hasUseStrictDirective d.body = false) :
    Valid ctx d.parameters ∧ Valid ctx d.body := by
  have fresh : d.args.any (fun n => n.symbol.any isBody && hasUseStrictDirective n) = false := by
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩
    all_goals simp [Form.args,Form.name,Form.parameters,ParameterAudit.Frame.node,no,Node.symbol,Option.any,isBody]
  have child {y : Node} (mem : y ∈ d.node.children) : Valid ctx y := by
    refine valid.child mem ?_
    have equal : mode ctx.cfg.strict d.node = ctx.cfg.strict ∧ pendingArrow d.node y = false := by
      unfold Form.node Form.kind Functions.goal
      cases d.async <;> cases d.generator <;> cases ctx.cfg.strict <;> exact ⟨rfl,rfl⟩
    have disabled : entersStrictFunction d.node y = false := by
      unfold entersStrictFunction
      unfold Node.symbol at fresh
      cases y <;> simp only [Form.node,Node.symbol,Node.children,fresh,Bool.and_false,Bool.false_and]
    intro rest
    simp [equal.1,equal.2,childStrict,disabled]
  exact ⟨child (by simp [Form.node,Form.args,Node.children]),child (FunctionBody.Expression.member d)⟩

theorem operands (p : Input ctx k x) (s : Directive.Supply ctx x)
    (perm : Nested.Site ctx x)
    (yes : expression x = true) : Functions.Operands ctx x := by
  intro d eq good _ path
  subst x
  have test := (expression_iff d).mp yes
  cases on : hasUseStrictDirective d.body with
  | false =>
    obtain ⟨params,code⟩ := off p.valid on
    have same : d.inner ctx.cfg = ctx.cfg := by simp [Form.inner,on]
    constructor
    · rw [same]
      exact ParameterOperands.layout s.toSupply good.1 ⟨_,Functions.param_occurrence d⟩
        params (0::path)
    · unfold Functions.Body
      rw [same]
      have loc := (child (FunctionBody.Expression.member d)).position
      exact compile_body (Nested.supplied s perm) loc
        ⟨s.grammar loc,code⟩ (FunctionBody.Expression.body_kind d) test _ _
  | true =>
    obtain ⟨params,code⟩ := Directive.function_enters on
    constructor
    · rw [Directive.function_inner d on ctx]
      exact ParameterOperands.layout (Directive.innerSupply s params) good.1 (.self _)
        (Directive.input s p.valid params (k := .FormalParameters) rfl).valid (0::path)
    · have site := Directive.input s p.valid code (k := FunctionBody.Expression.bodyKind d) rfl
      unfold Functions.Body
      rw [Directive.function_inner d on ctx]
      exact compile_body (Nested.supplied (Directive.Supply.inherited (Directive.innerSupply s code)) (perm.enter code)) (.self _) site
        (FunctionBody.Expression.body_kind d) test _ _


theorem loose (p : Input ctx k x) (m : k ∈ Functions.kinds)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x) (offMode : ctx.cfg.strict = false)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (checked : checkFunction ctx.cfg x = .ok ())
    (s : Directive.Supply ctx x) (yes : expression x = true) : Typed ctx x := by
  apply Functions.typed p m
  intro d eq good
  subst x
  obtain ⟨strict,query⟩ := Classes.mode_at found (scriptIsStrict n) false
  let actual : Context := {ctx with cfg := {ctx.cfg with strict}}
  have same : actual.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict} :=
    congrArg (fun cfg : Config => {cfg with strict}) aligned
  have original := Functions.static_script (ctx := actual) ok found query same
  have static : Functions.Static ctx d :=
    ⟨checked,original.scope,validLabelsFor_weaken original.labels (by
      simp [Form.inner,actual,offMode]; intro h; simp [h]) rfl rfl⟩
  refine ⟨static,fun path => ?_⟩
  obtain ⟨params,program,code,names,vars,brk,cont⟩ :=
    operands p s (Nested.scriptSite ok found (.inl offMode) aligned) yes d rfl good static path
  refine ⟨program,?_,code,names,vars,brk,cont⟩
  cases on : hasUseStrictDirective d.body with
  | true => exact Directive.actual_parameters ok found aligned good on params
  | false =>
    have pos : Within n d.parameters := ⟨_,occurrence_append found (Functions.param_occurrence d)⟩
    have same : (d.inner ctx.cfg).strict = false := by simp [Form.inner,offMode,on]
    have mod : (d.inner ctx.cfg).moduleGoal = false := by rw [aligned]; rfl
    exact Weak.for_layout ok same mod good.1 (by decide) pos (Functions.parameter_names static) params

end Ecma262.Runtime.ExpressionCoverage.FunctionLists
