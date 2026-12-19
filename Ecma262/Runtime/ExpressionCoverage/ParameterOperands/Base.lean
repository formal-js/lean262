module

public import Ecma262.Runtime.ModuleCoverage.Expressions.Address
public import Ecma262.Runtime.StatementAudit.BindingPatterns
public import Ecma262.Runtime.StatementAudit.Hoistable.Operands
public import Ecma262.Runtime.ExpressionCoverage.Core

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.ParameterOperands
open Grammar SourceCode StrictMode AnnexC ScriptSyntax StatementAudit ParameterAudit
open ASI

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {ctx : Context} {top n y : Node} {k : NT} {ts : Grammar.Stream} {ρ : Env}
  {xs : List Node} {f : Frame}

/-- The generated grammar and source spans are recovered from one
actual source. The induction hypothesis handles expressions inside
binding patterns as well as top-level parameter defaults. -/
structure Supply (ctx : Context) (top : Node) : Prop where
  smaller : Smaller ctx top
  strict : (ctx.cfg.strict || ctx.cfg.moduleGoal) = ctx.cfg.strict
  agree : BindingPatterns.Aligned top
  grammar : ∀ {j span env cs}, Within top (.production j span env cs) →
    Bindings.Retained ctx.grammar j (.production j span env cs)

theorem supply (parsed : RefinedText ctx.grammar goal args src n)
    (loc : Within n top) (ih : Smaller ctx top)
    (strict : (ctx.cfg.strict || ctx.cfg.moduleGoal) = ctx.cfg.strict) : Supply ctx top := by
  refine ⟨ih,strict,BindingPatterns.aligned parsed loc,?_⟩
  intro j span env cs pos
  obtain ⟨_,found⟩ := loc.trans pos
  exact ModuleCoverage.Expressions.retained parsed found

theorem pattern (h : Supply ctx top) (loc : Within top (f.node .BindingPattern))
    (valid : Valid ctx (f.node .BindingPattern)) (path : List Nat) :
    inputs ctx.realm ctx.opts ctx.cfg path (f.node .BindingPattern) :=
  BindingPatterns.patternWithin ⟨h.grammar loc,valid⟩ loc
    (BindingPatterns.Ready.of_smaller h.strict h.agree h.smaller) path

theorem initializer (h : Supply ctx top) (loc : Within top (f.node .Initializer))
    (valid : Valid ctx (f.node .Initializer)) (path : List Nat) :
    inputs ctx.realm ctx.opts ctx.cfg path (f.node .Initializer) :=
  Yield.initializer ⟨h.grammar loc,valid⟩
    (fun _ mem => (h.smaller _ (loc.child mem)).get (by decide)) path false

def layers := [NT.FormalParameters,.FormalParameterList,.FormalParameter,.FunctionRestParameter,
  .UniqueFormalParameters,.PropertySetParameterList,.ArrowFormalParameters,.ArrowParameters,
  .AsyncArrowBindingIdentifier,.BindingElement,.SingleNameBinding,.BindingRestElement]

theorem child (valid : Valid ctx (.production k ts ρ xs)) (m : k ∈ layers)
    (mem : y ∈ xs) : Valid ctx y := by
  refine valid.child mem ?_
  intro rest
  have code (j : NT) : functionCode k j = false := by
    simp only [layers,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have eq : mode ctx.cfg.strict (.production k ts ρ xs) = ctx.cfg.strict ∧
      pendingArrow (.production k ts ρ xs) y = false := by
    simp only [layers,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      cases ctx.cfg.strict <;> exact ⟨rfl,rfl⟩
  have off : entersStrictFunction (.production k ts ρ xs) y = false := by
    unfold entersStrictFunction
    cases y.symbol <;> simp [Node.symbol,code]
  simp [eq.1,eq.2,childStrict,off]

end Ecma262.Runtime.ExpressionCoverage.ParameterOperands
