module

public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series.Arrow
public import Ecma262.Runtime.ExpressionCoverage.Arrow.Returns

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Weak
open Grammar SourceCode AnnexC ArrowAudit
open ParameterAudit (Frame)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {ctx : Context} {k : NT} {x n head params body : Node} {src : Source}
    {path addr : List Nat} {ts l u : Grammar.Stream}
    {ρ : Env} {f : Frame} {cfg : Config} {async : Bool}

namespace Arrows

private theorem empty_simple (test : Arrow.simpleBody (block async ts ρ l f u) = true) :
    FunctionBody.simple (f.node (blockGoal async)) = true := by
  cases async <;>
    simp only [Arrow.simpleBody,block,bodyGoal,blockGoal,Node.children,Frame.node] at test
  all_goals
    split at test <;> try contradiction
    all_goals
      rename_i eq
      simp at eq
    all_goals rw [Frame.node,eq.2.1.2.2]; rfl

theorem plain_block (yes : Arrow.Returns.plain x = true)
    (form : Shape k x head params (block (k == .AsyncArrowFunction) ts ρ l f u)) :
    FunctionBody.simple (f.node (blockGoal (k == .AsyncArrowFunction))) = true := by
  rcases Bool.or_eq_true_iff.mp yes with old|braces
  · exact empty_simple (Arrow.plain_fields old form).2.2
  · cases form <;> exact (Bool.and_eq_true_iff.mp braces).2

/-- The supported lists introduce no declarations or escaping jumps.
Function definitions inside expressions create their own scopes. -/
theorem block_checks (test : FunctionBody.simple (f.node (blockGoal async)) = true) :
    let body := block async ts ρ l f u
    validLabelsFor cfg body = true ∧ checkScope body = .ok () := by
  cases async
  · have shape := (FunctionBody.ordinary_iff (x := f.node .FunctionBody)).mp test
    generalize eq : f.node .FunctionBody = node at shape
    cases shape with
    | series test _ => exact FunctionBody.Series.ordinary_checks test eq
    | _ =>
      change validLabelsFor cfg (.production .ConciseBody ts ρ
        [.terminal l,f.node .FunctionBody,.terminal u]) = true ∧
        checkScope (.production .ConciseBody ts ρ
          [.terminal l,f.node .FunctionBody,.terminal u]) = .ok ()
      rw [eq]; exact ⟨rfl,rfl⟩
  · obtain ⟨us,σ,ys,eq,shape⟩ :=
      FunctionBody.simple_wrapped (k := .AsyncFunctionBody) (by decide) test
    generalize Node.production .FunctionBody us σ ys = node at shape eq
    cases shape with
    | series test _ => exact FunctionBody.Series.async_checks test eq
    | _ =>
      unfold block Frame.node
      rw [eq]; exact ⟨rfl,rfl⟩

theorem no_directive (yes : Arrow.Returns.plain x = true) (form : Shape k x head params body) :
    hasUseStrictDirective body = false := by
  cases form.bodyForm with
  | expr => cases k == .AsyncArrowFunction <;> rfl
  | block => exact FunctionBody.Braces.noDirective_block (plain_block yes form)

theorem stat (checked : checkFunction ctx.cfg x = .ok ())
    (yes : Arrow.Returns.plain x = true) : Arrow.Static ctx x := by
  refine ⟨checked,?_⟩
  intro j hd ps b form
  cases form.bodyForm with
  | expr => cases j == .AsyncArrowFunction <;> exact ⟨rfl,rfl⟩
  | block => exact block_checks (plain_block yes form)

end Arrows

end Ecma262.Runtime.ExpressionCoverage.Weak
