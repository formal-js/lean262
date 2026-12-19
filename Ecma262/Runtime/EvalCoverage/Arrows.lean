module

public import Ecma262.Runtime.EvalCoverage.Header

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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
open ArrowAudit
variable {f : ParameterAudit.Frame} {head params : Node} {l u : Grammar.Stream} {cfg : Config}

theorem labelEq (eq : ∀ q, Labels.inspect q x {} = Labels.inspect q y {}) :
    validLabelsFor cfg x = validLabelsFor cfg y := by
  simp only [validLabelsFor,validLabels,containsDuplicateLabels,containsUndefinedBreakTarget,
    containsUndefinedContinueTarget,eq]

private theorem blockChecks (site : Site ctx x) (yes : arrows x = true)
    (form : Shape k x head params (block (k == .AsyncArrowFunction) ts ρ l f u)) :
    let b := block (k == .AsyncArrowFunction) ts ρ l f u
    validLabelsFor (inner ctx.cfg b) b = true ∧ checkScope b = .ok () := by
  let b := block (k == .AsyncArrowFunction) ts ρ l f u
  let v := f.node (blockGoal (k == .AsyncArrowFunction))
  have sub := site.down (FunctionBody.Braces.position form)
  have test := Arrows.block_test yes form
  have eq : ∀ q, Labels.inspect q b {} = Labels.inspect q v {} := by
    intro q; unfold b v; cases k == .AsyncArrowFunction <;> exact Bool.or_false _
  have same : checkScope b = checkScope v := by
    unfold b v; cases k == .AsyncArrowFunction <;> rfl
  refine ⟨(labelEq eq).trans ?_,same.trans (bodyScope sub test)⟩
  cases on : hasUseStrictDirective b with
  | false =>
    rw [show inner ctx.cfg b = ctx.cfg by simp [inner,on]]
    exact body_labels sub.cert test
  | true =>
    rw [show inner ctx.cfg b = (Classes.strict ctx).cfg by simp [inner,on,Classes.strict]]
    exact body_labels (site.enter (Directive.Arrows.code_path form on)).cert test

theorem typedArrow (site : Site ctx x) (p : Input ctx k x)
    (m : k ∈ Arrow.kinds) (s : Directive.Supply ctx x) (yes : arrows x = true) : Typed ctx x := by
  have tags : ∀ j ∈ Arrow.kinds, some j ≠ some NT.FunctionBody ∧ some j ≠ some NT.ClassTail := by decide
  have checked := site.checked (by rw [p.tag]; exact (tags k m).1) (by rw [p.tag]; exact (tags k m).2)
  have more := arrow p s site yes
  refine Arrow.typed p m ⟨⟨checked,?_⟩,fun _ _ _ _ form path =>
    header site checked form (more.parameters _ _ _ _ form path),
    fun _ _ _ _ _ _ _ _ form => Arrow.concise s.smaller form,more.braces⟩
  intro j hd ps b form
  cases form.bodyForm with
  | expr => cases j == .AsyncArrowFunction <;> exact ⟨rfl,rfl⟩
  | block => exact blockChecks site yes form

end Ecma262.Runtime.EvalCoverage
