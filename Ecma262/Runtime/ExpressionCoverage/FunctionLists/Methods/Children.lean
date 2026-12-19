module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Methods.Scope

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists
open Grammar SourceCode StrictMode AnnexC MethodDefinitionAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {x n : Node} {addr : List Nat} {src : Source}
  {entry : Entry} {features : Features}

/-- The key expression remains in the surrounding mode. The method
parameters and code share the mode selected by the directive prologue. -/
theorem methods_using (p : Input ctx .MethodDefinition x) (s : Directive.Supply ctx x)
    (ok : CheckedTree entry features src n) (loc : Within n x) (auth : Nested.Site ctx x)
    (yes : methodBody x = true)
    (outerCode : Supplied ctx Nested.accepts x)
    (strictCode : ∀ y, Directive.Enters x y → Supplied (Classes.strict ctx) Nested.accepts y) :
    ObjectMethods.Children ctx x where
  parameters k core parts d ops path := by
    cases directive : hasUseStrictDirective (parts.code k) with
    | false =>
      by_cases g : k = .getter
      · subst k
        cases d.layout
        trivial
      obtain ⟨pos,valid⟩ := ParameterOperands.method_parameters_off p d g directive
      have same : parts.inner ctx.cfg k = ctx.cfg := by simp [Parts.inner,directive]
      rw [same]
      exact ParameterOperands.layout s.toSupply ops.2 pos valid (0::path)
    | true => exact Directive.strict_parameters p s d ops directive (0::path)
  code k core parts d ops path pass params := by
    have pos := ObjectMethods.Returns.position d
    have tag : k.bodyTag ∈ FunctionBody.kinds := by cases k <;> decide
    have test := (methodBody_iff d).mp yes
    have scope := body_scope_at ok (loc.trans pos) test
    let tail := Tail.functionRoot (parts.inner ctx.cfg k).strict (parts.code k)
    cases directive : hasUseStrictDirective (parts.code k) with
    | false =>
      have same : parts.inner ctx.cfg k = ctx.cfg := by simp [Parts.inner,directive]
      have code := ObjectMethods.Returns.input_off p d directive
      obtain ⟨program,done,lex,vars,brk,cont⟩ := compile_body
        outerCode pos code tag test (1::path) tail
      refine ⟨program,pass,params,?_,lex,?_,?_⟩
      · change LoopAudit.compile _ _ _ _ _ tail = _
        rw [same]
        exact done
      · rw [same]; exact body_labels (auth.cert.down pos) test
      · rw [brk,cont,(FunctionDefinitionAudit.body_names lex vars).mp scope]; rfl
    | true =>
      have same : parts.inner ctx.cfg k = (Classes.strict ctx).cfg := by
        simp [Classes.strict,Parts.inner,directive]
      have site := Directive.method_code_enters d directive
      have code := Directive.input s p.valid site (k := k.bodyTag) rfl
      obtain ⟨program,done,lex,vars,brk,cont⟩ := compile_body
        (strictCode _ site)
        (.self _) code tag test (1::path) tail
      refine ⟨program,pass,params,?_,lex,?_,?_⟩
      · change LoopAudit.compile _ _ _ _ _ tail = _
        rw [same]
        exact done
      · rw [same]; exact body_labels (auth.enter site).cert test
      · rw [brk,cont,(FunctionDefinitionAudit.body_names lex vars).mp scope]; rfl

end Ecma262.Runtime.ExpressionCoverage.FunctionLists
