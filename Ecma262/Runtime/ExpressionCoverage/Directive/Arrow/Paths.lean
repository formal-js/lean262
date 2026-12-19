module

public import Ecma262.Runtime.ExpressionCoverage.ParameterOperands.Arrow

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Directive.Arrows
open Grammar SourceCode AnnexC StrictMode ArrowAudit
open ParameterAudit (Frame)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : Context} {k : NT} {x n head params b : Node} {src : Source}
    {path addr : List Nat} {ts l u : Grammar.Stream}
    {ρ : Env} {f : Frame} {cfg : Config} {async : Bool}

/-- For an async cover, the `async` token in the refined head
retains the surrounding mode. The formal list at [0,1] receives
the directive via the pending-arrow bit. -/
theorem parameters_path (form : Shape k x head params b)
    (directive : hasUseStrictDirective b = true) :
    ∃ path, occurrence x path = some params ∧
      ∀ outer pending, atPath outer x path pending = some true := by
  have entered := form.strictMode.2.trans directive
  cases form
  case' ordinary => refine ⟨[0],rfl,?_⟩
  case' direct => refine ⟨[1],rfl,?_⟩
  case' covered => refine ⟨[0,1],rfl,?_⟩
  all_goals
    intro outer pending
    cases outer
    · simp only [atPath,Node.children,List.getElem?_cons_zero,List.getElem?_cons_succ,
        Bind.bind,Option.bind]
      simp only [mode,Frame.node,childStrict,pendingArrow,entersStrictFunction,functionCode,
        Contains.ordinaryOrGenerator,Node.children,Node.symbol] at entered ⊢
      simp_all
    · rfl

theorem code_path
    (form : Shape k x head params (block (k == .AsyncArrowFunction) ts ρ l f u))
    (directive : hasUseStrictDirective (block (k == .AsyncArrowFunction) ts ρ l f u) = true) :
    ∃ path, occurrence x path = some (f.node (blockGoal (k == .AsyncArrowFunction))) ∧
      ∀ outer pending, atPath outer x path pending = some true := by
  have entered := form.strictMode.1.trans directive
  cases form
  case' ordinary => refine ⟨[2,1],rfl,?_⟩
  case' direct => refine ⟨[3,1],rfl,?_⟩
  case' covered => refine ⟨[2,1],rfl,?_⟩
  all_goals
    intro outer pending
    simp only [atPath,Node.children,block,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Bind.bind,Option.bind,childStrict] at entered ⊢
    simp only [entered,Bool.true_or,Bool.or_true]
    rfl

end Ecma262.Runtime.ExpressionCoverage.Directive.Arrows
