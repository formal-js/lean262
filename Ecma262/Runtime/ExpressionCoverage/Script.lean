module

public import Ecma262.Runtime.ExpressionCoverage.Script.Strict

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Script
open Grammar SourceCode StrictMode AnnexC ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {src : Source} {n x y : Node} {k : NT}

theorem support (ok : Accepted .script (sourceFeatures r opts) src n)
    (test : covers n = true) (loc : Within n x) : Support (script r opts n) x := by
  intro y site ih
  have sub := loc.trans site
  refine components ih ?_ ?_ ?_
  · intro p
    refine Objects.typed p ⟨fun z pos => (ih z pos).get (by decide),?_⟩
    intro z pos method _ _
    obtain ⟨_,found⟩ := sub.trans pos.position
    have child : Smaller (script r opts n) z := fun _ b => ih _ (pos.position.below b)
    have yes := methods test sub z pos method.tag
    have params := parameters ok test (sub.trans pos.position) child
    rcases outer_mode found with loose|exactMode
    · exact FunctionLists.method_loose method ok found loose aligned params yes
    · exact FunctionLists.method_script method ok found exactMode aligned params yes
  · intro p
    have inside := class_support ok test sub (.inl p.tag)
    exact Classes.Methods.of_methods p (CheckedTree.of_accepted ok) sub inside (strict_methods ok test sub (.inl p.tag) inside)
      (StaticSeries.Resources.blocks (ctx := script r opts n) (CheckedTree.of_accepted ok) sub rfl inside (blocks test sub)
        (.inl p.tag) (Classes.Methods.alignment aligned))
  intro k m p
  obtain ⟨_,found⟩ := id sub
  exact functional ok test sub ⟨_,found,outer_mode found⟩ aligned
    (parameters ok test sub ih) m p

/-- Available at each actual expression subtree of this Script. -/
def Supply (r : Realm) (opts : Options) (n : Node) :=
  ∀ x, Within n x → Solved (script r opts n) x

theorem supply (ok : Accepted .script (sourceFeatures r opts) src n)
    (test : covers n = true) : Supply r opts n :=
  fun _ loc => solved (support ok test loc)

theorem directive_supply (ok : Accepted .script (sourceFeatures r opts) src n)
    (test : covers n = true) : ∀ x, Within n x → Directive.Supply (script r opts n) x :=
  fun _ loc => parameters ok test loc (fun _ b => supply ok test _ (loc.trans b.position))

theorem Supply.of_core (clean : core n = true) : Supply r opts n :=
  fun _ loc => core_solved (core_down clean loc) _

theorem Supply.typed (h : Supply r opts n) (loc : Within n x) (m : k ∈ categories)
    (ordinary : k ≠ .CoalesceExpressionHead) (p : Input (script r opts n) k x) :
    Typed (script r opts n) x :=
  (h _ loc).typed m ordinary p

end Ecma262.Runtime.ExpressionCoverage.Script
