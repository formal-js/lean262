module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.Syntax
public import Ecma262.Runtime.ExpressionCoverage.Directive.Region

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested
open Grammar SourceCode AnnexC StrictMode ScriptSyntax LoopAudit
open StatementAudit
open LegacyAudit (Pass)
open Flow (Aligned AtMode outer)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
variable {ctx : Context} {x y n root : Node} {f : ParameterAudit.Frame} {path : List Nat}
  {entry : Entry} {src : Source} {d : Hoistable.Form}
open StatementAudit.Bindings (Retained)
open Hoistable (Form)
open FunctionBody.Declaration (bodyKind member)
variable {ts : Stream} {ρ : Env} {k : NT} {xs : List Node} {cfg : Config}

theorem form (p : Retained cfg k (.production k ts ρ xs))
    (ok : header (.production k ts ρ xs) = true) :
    ∃ d : Form, Node.production k ts ρ xs = d.node ∧ d.Good := by
  simp only [header,Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true'] at ok
  generalize he : Node.production k ts ρ xs = z at p
  cases p with
  | @make σ u rest ys refined lic step mask =>
    have same : ρ = σ := by cases step <;> cases he <;> rfl
    cases same
    rw [← he]
    exact Hoistable.from_refinement lic step he ok.1.1.2 ok.1.1.1

theorem supply_down (s : Directive.Supply ctx root) (pos : Within root x) :
    Directive.Supply ctx x :=
  ⟨⟨fun y sub => s.smaller y (pos.below sub),s.strict,
    fun y loc => s.agree y (pos.trans loc),fun loc => s.grammar (pos.trans loc)⟩,
    fun y on => s.inner y (on.trans pos)⟩

theorem parameters_mem (d : Form) : d.parameters ∈ d.node.children := by
  simp [Form.node,Node.children,Form.args]

theorem enters (on : hasUseStrictDirective d.body = true) :
    Directive.Enters d.node d.parameters ∧ Directive.Enters d.node d.body := by
  refine ⟨entered (parameters_mem d) ?_ on,entered (member d) ?_ on⟩
  · unfold Form.kind Hoistable.goal
    cases d.async <;> cases d.generator <;> rfl
  · unfold Form.kind Hoistable.goal Form.body
    cases d.async <;> cases d.generator <;> rfl

theorem off (valid : Valid ctx d.node) (no : hasUseStrictDirective d.body = false) :
    Valid ctx d.parameters ∧ Valid ctx d.body := by
  have fresh : d.args.any (fun n => n.symbol.any isBody && hasUseStrictDirective n) = false := by
    simp [Form.args,Form.name,Form.parameters,ParameterAudit.Frame.node,no,Node.symbol,Option.any,isBody]
  have child {y : Node} (mem : y ∈ d.node.children) : Valid ctx y := by
    refine valid.child mem ?_
    have equal : mode ctx.cfg.strict d.node = ctx.cfg.strict ∧ pendingArrow d.node y = false := by
      unfold Form.node Form.kind Hoistable.goal
      cases d.async <;> cases d.generator <;> cases ctx.cfg.strict <;> exact ⟨rfl,rfl⟩
    have disabled : entersStrictFunction d.node y = false := by
      unfold entersStrictFunction
      unfold Node.symbol at fresh
      cases y <;> simp only [Form.node,Node.symbol,Node.children,fresh,Bool.and_false,Bool.false_and]
    intro rest
    simp [equal.1,equal.2,childStrict,disabled]
  exact ⟨child (parameters_mem d),child (FunctionBody.Declaration.member d)⟩

theorem parts (s : Directive.Supply ctx d.node) (v : Valid ctx d.node) :
    (Directive.Supply (inner ctx d) d.parameters ∧ Valid (inner ctx d) d.parameters) ∧
    (Directive.Supply (inner ctx d) d.body ∧ Valid (inner ctx d) d.body) := by
  cases on : hasUseStrictDirective d.body with
  | false =>
    rw [inner_off on]
    obtain ⟨params,code⟩ := off v on
    exact ⟨⟨supply_down s (child (parameters_mem d)).position,params⟩,
      supply_down s (child (member d)).position,code⟩
  | true =>
    rw [inner_on on]
    obtain ⟨params,code⟩ := enters on
    exact ⟨⟨Directive.Supply.inherited (Directive.innerSupply s params),
      (Directive.input s v params (k := .FormalParameters) rfl).valid⟩,
      Directive.Supply.inherited (Directive.innerSupply s code),
      (Directive.input s v code (k := bodyKind d) rfl).valid⟩

theorem inputs (s : Directive.Supply ctx d.node) (v : Valid ctx d.node)
    (src : Site ctx d.node) (good : d.Good) (checked : Hoistable.Static ctx.cfg d name)
    (ready : Directive.Supply (inner ctx d) d.body → Valid (inner ctx d) d.body →
      Supplied (inner ctx d) accepts d.body)
    (test : body accepts d.body = true) :
    ∃ program, Hoistable.Inputs ctx.realm ctx.opts ctx.cfg path d program := by
  obtain ⟨⟨params,pv⟩,code,bv⟩ := parts s v
  have operand := ParameterOperands.layout params.toSupply good.1 (.self _) pv (0::path)
  have names := Hoistable.parameter_names checked
  have args := (inner_parameters src).parameters good.1 (by decide) names operand
  obtain ⟨program,run,lex,vars,brk,cont⟩ := compile_body
    (ready code bv) (.self _) ⟨code.grammar (.self _),bv⟩
    (FunctionBody.Declaration.body_kind d) test (1::path) (d.bodyTail ctx.cfg)
  exact ⟨program,args,run,lex,vars,brk,cont⟩

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested
