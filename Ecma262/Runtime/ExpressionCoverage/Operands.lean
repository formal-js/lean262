module

public import Ecma262.Runtime.ExpressionCoverage.Descent
public import Ecma262.Runtime.ExpressionCoverage.Arguments

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage
open Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {ctx : Context} {x y z : Node} {k : NT}

def ordinary (k : NT) := categories.contains k && k != .CoalesceExpressionHead

theorem Solved.get (h : Solved ctx y) (ok : ordinary k = true)
    (p : Input ctx k y) : Typed ctx y := by
  simp [ordinary] at ok
  exact h.typed ok.1 ok.2 p

theorem Smaller.calls (ih : Smaller ctx x) (loc : Within x y) (ks : List NT)
    (ok : ks.all ordinary = true) :
    ∀ z ∈ y.children, ∀ j ∈ ks, Input ctx j z → Typed ctx z :=
  fun z mem _ h => (ih z (loc.child mem)).get (List.all_eq_true.mp ok _ h)

theorem Smaller.operator_output (ih : Smaller ctx x) (p : Input ctx k x) (m : k ∈ operators) :
    Binary.Output ctx k x := by
  simp only [operators,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with (bin|unary)|rfl|rfl
  · apply Binary.output p bin
    intro y mem j kind sub
    have includeAll : Binary.levels.all categories.contains = true := by decide
    exact (ih y (child mem)).expression j
      (List.contains_iff_mem.mp (List.all_eq_true.mp includeAll j kind)) sub
  · exact (Unary.typed_level p unary (ih.calls (.self x) _ (by decide))).output
  · exact (Assignment.typed p ⟨ih.calls (.self x) _ (by decide),
      fun y m => (ih y (child m)).pattern⟩).output
  · exact (Yield.typed p (fun y m => (ih y (child m)).get (by decide))).output

theorem Smaller.primary (ih : Smaller ctx x) (p : Input ctx .PrimaryExpression x) :
    Primary.Ready ctx x := by
  intro y mem j kind sub
  have h := ih y (child mem)
  by_cases tagged : j = .TemplateLiteral
  · subst j
    obtain ⟨ts,ρ,xs,rfl⟩ := sub.shape
    exact h.untagged _ _ _ rfl (Primary.template_untagged p mem) sub
  · have checked : Primary.childKinds.all (fun j => j == .TemplateLiteral || ordinary j) = true :=
      by decide
    have good := Bool.or_eq_true_iff.mp (List.all_eq_true.mp checked j kind)
    exact h.get (good.resolve_left (by simpa using tagged)) sub

theorem Smaller.optional (ih : Smaller ctx x) : Left.Ready ctx x := by
  refine ⟨ih.calls (.self x) _ (by decide),?_⟩
  intro y mem _
  have below := (child mem).position
  constructor
  · intro parent pre z here
    exact (ih z ((below.trans pre.descendant).child here)).get (by decide)
  · intro parent pre z here
    exact (ih z ((below.trans pre.descendant).child here)).arguments

theorem Smaller.direct (ih : Smaller ctx x) (loc : Within x y) : Calls.Direct ctx y where
  expressions := ih.calls loc _ (by decide)
  arguments z mem := (ih z (loc.child mem)).arguments
  templates ts ρ xs mem := (ih _ (loc.child mem)).tagged _ _ _ rfl

theorem Smaller.call (ih : Smaller ctx x) : Calls.Ready ctx x where
  toDirect := ih.direct (.self x)
  member _ mem _ := ih.direct (child mem).position

theorem Smaller.member (ih : Smaller ctx x) : Member.Ready ctx x where
  expr := ih.calls (.self x) _ (by decide)
  args _ mem := (ih _ (child mem)).arguments
  template _ _ _ mem := (ih _ (child mem)).tagged _ _ _ rfl
  superKey _ mem _ _ sub := (ih _ ((child mem).position.child sub)).get (by decide)

theorem Smaller.arguments (ih : Smaller ctx x) (p : Input ctx .Arguments x) : ArgsReady ctx x := by
  apply Arguments.ready p
  intro y atArg
  exact (ih y ⟨atArg.descendant,atArg.smaller⟩).get (by decide)

end Ecma262.Runtime.ExpressionCoverage
