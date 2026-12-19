module

public import Ecma262.Runtime.EvalCoverage.Arrows

@[expose] public section

namespace Ecma262.Runtime.EvalCoverage
open Grammar SourceCode StrictMode AnnexC ScriptSyntax
open ExpressionCoverage ExpressionCoverage.FunctionLists
open ExpressionCoverage.FunctionLists.Nested (Site)
open LegacyAudit (Pass)
open StatementAudit.Hoistable (operands)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : ExpressionCoverage.Context} {x y n : Node} {k : NT} {src : Source}
  {d : Option EvalContext} {r : Realm} {opts : Options} {path : List Nat}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node}

variable {entry : Entry}

theorem strictAligned (same : Flow.Aligned ctx entry) : Flow.Aligned (Classes.strict ctx) entry := by
  unfold Flow.Aligned Classes.strict at *
  rw [same]

theorem methodsReady (site : Site ctx x) (s : Directive.Supply ctx x) :
    Classes.Methods.Ready ctx x := by
  intro z b p
  exact method (site.down b.position) p (Nested.supply_down s b.position)
    (Script.methods (Total.expressionCoverage site) (.self _) z b p.tag)

/-- Dynamic source is allowed to mention caller-dependent forms. The
expression induction only needs the checks valid at the actual site. -/
theorem remaining (site : Site ctx x) (s : Directive.Supply ctx x)
    (ok : CheckedTree entry (sourceFeatures ctx.realm ctx.opts) src n) (loc : Within n x)
    (aligned : ctx.grammar = entry.config (sourceFeatures ctx.realm ctx.opts))
    (same : Flow.Aligned ctx entry) : Remaining ctx x := by
  have test := Total.expressionCoverage site
  refine components s.smaller ?_ ?_ ?_
  · intro p
    exact Objects.typed p ⟨fun z pos => (s.smaller z pos).get (by decide),
      fun z b q _ _ => methodsReady site s z b q⟩
  · intro p
    have tag := Or.inl (b := x.symbol = some .ClassDeclaration) p.tag
    have region := Directive.of_class (.self _) tag
    have sub := s.inner _ region
    exact Classes.Methods.of_methods p ok loc sub
      (methodsReady (site.enter region) (Directive.Supply.inherited (Directive.innerSupply s region)))
      (StaticSeries.Resources.blocks (ctx := ctx) ok loc aligned sub (Script.blocks test (.self _))
        tag (strictAligned same))
  · intro j m p
    have pass := Script.at_site test (.self _)
    unfold Script.allowed at pass
    rw [p.tag] at pass
    simp only [functions,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | exact typedArrow site p (by decide) s pass
      | exact function site p s (by decide) pass

theorem supply (site : Site ctx n) (ok : CheckedTree entry (sourceFeatures ctx.realm ctx.opts) src n)
    (aligned : ctx.grammar = entry.config (sourceFeatures ctx.realm ctx.opts))
    (same : Flow.Aligned ctx entry) (strict : (ctx.cfg.strict || ctx.cfg.moduleGoal) = ctx.cfg.strict) :
    Directive.Supply ctx n := by
  obtain ⟨goal,args,proof⟩ := ok.syntaxTree
  have parse : ASI.RefinedText ctx.grammar goal args src n := aligned.symm ▸ proof
  have inner : ∀ x, Directive.Enters n x → Smaller (Classes.strict ctx) x := by
    intro x region child below
    apply solved
    intro y pos ih
    have loc := below.position.trans pos
    exact remaining ((site.enter region).down loc)
      (Directive.Supply.inherited (ParameterOperands.supply parse (region.within.trans loc) ih rfl))
      ok (region.within.trans loc) aligned (strictAligned same)
  refine ⟨ParameterOperands.supply parse (.self _) ?_ strict,inner⟩
  intro child below
  apply solved
  intro y pos ih
  have loc := below.position.trans pos
  exact remaining (site.down loc)
    ⟨ParameterOperands.supply parse loc ih strict,fun _ e => inner _ (e.trans loc)⟩ ok loc aligned same

end Ecma262.Runtime.EvalCoverage
