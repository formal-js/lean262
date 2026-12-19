module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.Compiler
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Methods.Children

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists
open Grammar SourceCode StrictMode AnnexC MethodDefinitionAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {x n : Node} {addr : List Nat} {src : Source}
  {entry : Entry} {features : Features}

theorem methods (p : Input ctx .MethodDefinition x) (s : Directive.Supply ctx x)
    (ok : CheckedTree entry features src n) (loc : Within n x) (auth : Nested.Site ctx x)
    (yes : methodBody x = true) : ObjectMethods.Children ctx x :=
  methods_using p s ok loc auth yes (Nested.supplied s auth) fun _ site =>
    Nested.supplied (Directive.Supply.inherited (Directive.innerSupply s site)) (auth.enter site)

theorem method_script (p : Input ctx .MethodDefinition x)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (s : Directive.Supply ctx x) (yes : methodBody x = true) : Objects.Method ctx x :=
  ObjectMethods.method_of_children ok found query aligned (methods p s (CheckedTree.of_accepted ok) ⟨_,found⟩
    (Nested.scriptSite ok found (.inr query) aligned) yes)

theorem method_module (p : Input ctx .MethodDefinition x)
    (ok : Accepted .module (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath true n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .module (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (s : Directive.Supply ctx x) (yes : methodBody x = true) : Objects.Method ctx x :=
  ObjectMethods.method_module_of_children ok found query aligned (methods p s (CheckedTree.of_accepted ok) ⟨_,found⟩
    (Nested.moduleSite ok found aligned) yes)

theorem method_loose (p : Input ctx .MethodDefinition x)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (loose : ctx.cfg.strict = false)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (s : Directive.Supply ctx x) (yes : methodBody x = true) : Objects.Method ctx x := by
  have mod : ctx.cfg.moduleGoal = false := by rw [aligned]; rfl
  have children := methods p s (CheckedTree.of_accepted ok) ⟨_,found⟩
    (Nested.scriptSite ok found (.inl loose) aligned) yes
  intro k core parts d ops path
  have pos := ObjectMethods.core_position ⟨_,found⟩ d
  refine children.code _ _ _ d ops path (Weak.method_checked ok pos d.layout ctx.cfg) ?_
  have args := children.parameters _ _ _ d ops path
  cases directive : hasUseStrictDirective (parts.code k) with
  | false =>
    exact Weak.method_header_off ok pos loose mod d.layout ops
      directive args
  | true => exact Directive.method_header ok found mod d ops directive args

end Ecma262.Runtime.ExpressionCoverage.FunctionLists
