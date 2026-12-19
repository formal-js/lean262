module

public import Ecma262.Runtime.CheckedTree
public import Ecma262.Runtime.StatementAudit.Remaining
public import Ecma262.Runtime.LabelAudit.Scope

@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar SourceCode AnnexC LabelAudit StrictMode

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {cfg c : Config} {nt k : NT}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node} {s : Site} {path atItem : List Nat}
  {x y n : Node}

theorem primary_at (ok : CheckedTree entry f src n)
    (found : occurrence n path = some x) :
    ∃ strict, validExpressionNode strict (entry.config f).moduleGoal f.callTargets x = true ∧
      ExpressionErrors.checkPrimary strict (entry.config f).moduleGoal false x = .ok () := by
  have checked := ok.checks
  have complete := ok.complete
  have stable := Supplemental.normalize_complete complete
  unfold checkTreeMode at checked
  simp only [stable,complete,ite_true,sequence_ok] at checked
  have expr := checked.1
  unfold ExpressionErrors.check at expr
  simp only [stable,complete,ite_true] at expr
  obtain ⟨strict,query⟩ := LegacyAudit.atMode found
    (entry.origin.initial n || (entry.config f).moduleGoal || hasUseStrictDirective n) false
  have here := checked_at expr found query
  split at here
  next good => exact ⟨strict,good,here⟩
  next => contradiction

theorem label_name (ok : Accepted .script f src n) (found : occurrence n path = some x)
    (tag : x.symbol = some .LabelIdentifier) : ∃ name, identifierStringValue x = some name := by
  obtain ⟨strict,_,primary⟩ := primary_at (CheckedTree.of_accepted ok) found
  obtain ⟨cfg,w,b,checked⟩ := (LegacyAudit.every ok path x found).localOk
  cases x with
  | terminal => contradiction
  | token => cases tag; contradiction
  | production kind source env nodes =>
    cases tag
    let label := Node.production .LabelIdentifier source env nodes
    change (do
      unless validIdentifier strict (Entry.script.config f).moduleGoal label do throw .syntaxError
      unless (identifierStringValue label).isSome do throw .stringLimit : ModuleResult Unit) =
      .ok () at primary
    cases value : identifierStringValue label with
    | some v => exact ⟨v,rfl⟩
    | none =>
      rw [value] at primary
      cases test : validIdentifier strict (Entry.script.config f).moduleGoal label <;> rw [test] at primary <;> contradiction

theorem occurrence_child (found : occurrence n path = some x) (pos : x.children[i]? = some y) :
    occurrence n (path ++ [i]) = some y := by
  induction path generalizing n with
  | nil => cases found; exact by simp [occurrence,pos]
  | cons j path ih =>
    cases child : n.children[j]? <;> simp [occurrence,child] at found ⊢
    exact ih found

theorem reach_occurrence (seen : Reach q origin n scope x) :
    ∃ path, occurrence n path = some x := by
  induction seen with
  | root => exact ⟨[],rfl⟩
  | step _ _ m ih =>
    obtain ⟨path,found⟩ := ih
    obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp m
    exact ⟨_,occurrence_child found pos⟩

end Ecma262.Runtime.StatementAudit
