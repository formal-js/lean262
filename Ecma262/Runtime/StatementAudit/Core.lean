module

public import Ecma262.Runtime.ExpressionCoverage.Script
public import Ecma262.Runtime.StatementAudit.Children
public import Ecma262.Runtime.StatementAudit.Conditional.Typed
public import Ecma262.Runtime.ExpressionCoverage.Core

@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar SourceCode ScriptSyntax
open ExpressionCoverage (Within core core_typed)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {cfg c : Config} {n y x z : Node} {root s t : Site}
    {ts : Grammar.Stream} {ρ : Env} {xs : List Node} {path : List Nat} {k : NT} {i : Nat}

theorem expressions_with (clean : ExpressionCoverage.Script.Supply r opts n) (loc : Within n s.tree) :
    ExprChildren r opts n s := by
  intro y mem p
  exact clean.typed (loc.child mem).position (by decide) (by decide) p

theorem Focus.within (f : Focus c k x path tail s) : Within x s.tree := by
  induction f with
  | leaf => exact .self _
  | next _ _ _ ih => exact (ExpressionCoverage.child (.head _)).position.trans ih

namespace Conditional

theorem Step.within (p : Step r n s i x t) : Within s.tree t.tree :=
  (ExpressionCoverage.child (List.mem_of_getElem? p.visit.child)).position.trans p.focus.within

theorem Below.within (p : Below r n root s) : Within root.tree s.tree := by
  induction p with
  | top => exact .self _
  | more _ step _ ih => exact ih.trans step.within

/-- Nested conditionals and expression, throw, debugger and empty
statements. Both arms must satisfy the check, even if the condition is
a constant and the other arm will never be evaluated. -/
def simpleTree (n : Node) :=
  !(pending.filter (fun k => k != .IfStatement && !simpleKinds.contains k)).any n.contains

theorem simple_at (h : simpleTree z = true) (atSite : Within z x)
    (sym : x.symbol = some k) (pendingKind : k ∈ pending)
    (other : k ≠ .IfStatement) (complex : k ∉ simpleKinds) : False := by
  have yes : k ∈ pending.filter (fun j => j != .IfStatement && !simpleKinds.contains j) := by
    simp [pendingKind,other,complex]
  have bad : (pending.filter (fun j => j != .IfStatement && !simpleKinds.contains j)).any z.contains = true := List.any_eq_true.mpr ⟨k,yes,atSite.contains sym⟩
  rw [simpleTree,bad] at h
  contradiction

theorem typed_with (clean : ExpressionCoverage.Script.Supply r opts n) (h : simpleTree root.tree = true) :
    TypedReady r opts n y root k := by
  constructor
  · intro t site
    apply expressions_with clean
    cases site with
    | condition _ target => exact ⟨_,target.occurrence⟩
    | statement _ p _ => exact ⟨_,p.here.1⟩
  · intro s below _ i pos ts ρ xs visit
    exact (simple_at h (below.within.child (List.mem_of_getElem? visit.child)).position
      (k := .FunctionDeclaration) rfl (by decide) (by decide) (by decide)).elim
  · intro s below i x t step k m sym other complex
    exact (simple_at h (below.within.trans step.within) sym m other complex).elim

end Conditional


end Ecma262.Runtime.StatementAudit
