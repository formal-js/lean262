module

public import Ecma262.Runtime.CheckedTree
public import Ecma262.Runtime.ExpressionCoverage.Classes.Grammar

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Classes
open Grammar SourceCode StrictMode
open AnnexC (occurrence checked_at sequence_ok)
open StatementAudit (Called)

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {ctx : Context} {root n x : Node} {ts : Stream} {ρ : Env} {xs : List Node}
    {path : List Nat} {entry : Entry} {features : Features} {src : Source}

theorem mode_at (found : occurrence root path = some x) (outer pending : Bool) :
    ∃ b, atPath outer root path pending = some b := by
  induction path generalizing root outer pending with
  | nil => exact ⟨_,rfl⟩
  | cons i rest ih =>
    cases slot : root.children[i]? with
    | none => simp [occurrence,slot] at found
    | some child =>
      simp only [occurrence,slot] at found
      simp only [atPath,slot]
      exact ih found _ _

/-- Class-tail checks come from the source-level traversal, separate from
the expression checks. This argument works underneath functions, arrows,
other classes, and all entry modes, including eval and modules. -/
theorem checked_at_site (ok : CheckedTree entry features src root) (loc : Within root n) :
    Checked ctx n := by
  intro ts ρ xs mem _
  obtain ⟨path,found⟩ := (loc.child mem).position
  obtain ⟨_,query⟩ := mode_at found (entry.origin.initial root) false
  have checked := ok.checks
  have complete := ok.complete
  have stable := Supplemental.normalize_complete complete
  unfold checkTreeMode at checked
  simp only [stable,complete,ite_true,sequence_ok] at checked
  have guard := checked_at checked.2.2 found query
  change (if validClassTail (.production .ClassTail ts ρ xs) then (.ok () : ModuleResult Unit)
    else .error .syntaxError) = _ at guard
  split at guard
  · assumption
  · contradiction

theorem empty_checked (noBody : n.contains .ClassBody = false) : Checked ctx n := by
  intro ts ρ xs mem _
  have absent : Grammar.Classes.child (.production .ClassTail ts ρ xs) .ClassBody = none := by
    apply List.find?_eq_none.mpr
    intro y m hit
    exact Bool.noConfusion (noBody.symm.trans
      (((child mem).position.child m).position.contains (beq_iff_eq.mp hit)))
  simp only [validClassTail,absent]

theorem body_has_element (loc : Within n (.production .ClassBody ts ρ xs))
    (h : Called ctx.grammar (.production .ClassBody ts ρ xs)) :
    n.contains .ClassElement = true := by
  cases StatementAudit.Classes.body h with | call list z =>
  cases z
  have sub := (loc.child (.head _)).position
  rcases StatementAudit.Classes.elements list with one|more
  · cases one with | call _ last =>
    cases last
    exact (sub.child (.head _)).position.contains rfl
  · cases more with | call _ rest =>
    cases rest with | call _ last =>
    cases last
    exact (sub.child (.tail _ (.head _))).position.contains rfl

theorem plain_checked (noElements : n.contains .ClassElement = false) : Checked ctx n := by
  intro ts ρ xs mem gen
  have loc := (child mem).position
  rcases StatementAudit.Classes.tail gen with empty|plain|baseOnly|both
  · cases empty with | word a =>
    cases a with | word z =>
    cases z
    rfl
  · cases plain with | word a =>
    cases a with | call body rest =>
    cases rest with | word z =>
    cases z
    exact False.elim (Bool.noConfusion (noElements.symm.trans
      (body_has_element (ctx := ctx) (loc.child (.tail _ (.head _))).position body)))
  · cases baseOnly with | call _ a =>
    cases a with | word rest =>
    cases rest with | word z =>
    cases z
    rfl
  · cases both with | call _ a =>
    cases a with | word rest =>
    cases rest with | call body last =>
    cases last with | word z =>
    cases z
    exact False.elim (Bool.noConfusion (noElements.symm.trans
      (body_has_element (ctx := ctx) (loc.child (.tail _ (.tail _ (.head _)))).position body)))

theorem simple_children (noBase : n.contains .ClassHeritage = false)
    (noMethods : n.contains .MethodDefinition = false)
    (noFields : n.contains .FieldDefinition = false)
    (noBlocks : n.contains .ClassStaticBlock = false) : Children ctx n := by
  constructor
  · intro _ loc tag
    exact False.elim (Bool.noConfusion (noBase.symm.trans (loc.position.contains tag)))
  · intro _ _ _ _ _ _ loc k m p
    obtain ⟨_,_,_,rfl⟩ := p.shape
    have bad := loc.position.contains (k := k) rfl
    simp only [memberKinds,StatementAudit.Classes.elementKinds,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> simp [noMethods,noFields,noBlocks] at bad

theorem plain_children (noBase : n.contains .ClassHeritage = false)
    (noElements : n.contains .ClassElement = false) : Children ctx n := by
  constructor
  · intro _ loc tag
    exact False.elim (Bool.noConfusion (noBase.symm.trans (loc.position.contains tag)))
  · intro _ loc tag
    exact False.elim (Bool.noConfusion (noElements.symm.trans (loc.position.contains tag)))

end Ecma262.Runtime.ExpressionCoverage.Classes
