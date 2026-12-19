module

public import Ecma262.Runtime.ExpressionCoverage.Typed

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.ModuleStatic
open Grammar SourceCode StrictMode AnnexC

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {features : Features} {src : Source} {n x : Node} {path : List Nat}

/-- At every depth, the function and scope checks of an accepted
module use strict code and the original module goal. -/
theorem outside (ok : Accepted .module features src n)
    (found : occurrence n path = some x) :
    (match x.symbol with
    | some .FunctionBody => checkScope x
    | some .ClassTail => unless validClassTail x do throw .syntaxError
    | _ => checkFunction (Entry.module.config features) x : ModuleResult Unit) = .ok () := by
  have all := ok.errors
  unfold check checkMode at all
  have checked := ((sequence_ok _ _).mp all).1
  have complete := ok.parsed.complete
  unfold checkTreeMode at checked
  simp only [Supplemental.normalize_complete complete,complete,ite_true,sequence_ok] at checked
  exact checked_at checked.2.2 found (inherited found false)

theorem statements (ok : Accepted .module features src n)
    (found : occurrence n path = some x) (tag : x.symbol = some .FunctionBody) :
    validLabelsFor (Entry.module.config features) x = true ∧ checkScope x = .ok () := by
  have outer := outside ok found
  rw [tag] at outer
  refine ⟨?_,outer⟩
  have all := ok.errors
  unfold check checkMode at all
  have checked := ((sequence_ok _ _).mp all).1
  have complete := ok.parsed.complete
  have stable := Supplemental.normalize_complete complete
  unfold checkTreeMode at checked
  simp only [stable,complete,ite_true,sequence_ok] at checked
  have checks := checked.2.1
  unfold validStatements at checks
  simp only [stable,complete,ite_true] at checks
  have here := ((sequence_ok _ _).mp (checked_at checks found (inherited found false))).2
  rw [tag] at here
  change (if validLabelsFor (Entry.module.config features) x then .ok () else
    if StatementErrors.oversizedLabel x then .error .stringLimit else .error .syntaxError :
    ModuleResult Unit) = .ok () at here
  split at here
  · assumption
  · split at here <;> contradiction

end Ecma262.Runtime.ExpressionCoverage.ModuleStatic
