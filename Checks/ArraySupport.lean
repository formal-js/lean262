import Ecma262.Runtime.ExpressionCoverage.Arrays
import Ecma262.Runtime.ExpressionCoverage.Assignment.Grammar
import Checks.ArrayLiteralAudit

namespace Checks.ArraySupport
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ExpressionCoverage
open Grammar.ASI ExpressionCoverage.Arrays
open Checks.ArrayLiteralAudit (mixed firstCode restCode trailing two)
open Checks.PatternAudit (lb rb rhs)
open Checks.ArgumentAudit (comma)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def ctx (r : Realm) : Context := ⟨r,{}, {}, {}⟩
variable (r : Realm)

private theorem checked (d : Parse {} .ArrayLiteral [] ts)
    (complete : fullyRefined (root d) = true) (same : restoreSpans [] (root d) = root d)
    (mode : hasUseStrictDirective (root d) = false)
    (ok : validExpressions {} (ctx r).web (root d) = .ok ()) :
    Input (ctx r) .ArrayLiteral (root d) := by
  refine ⟨same ▸ (Assignment.before_parse d).retained .unchanged [],complete,?_⟩
  intro path y strict whereIs query
  simp only [validExpressions,ExpressionErrors.check,Supplemental.normalize_complete complete,
    complete,ite_true,mode] at ok
  have localOk := AnnexC.checked_at ok whereIs query
  split at localOk
  · exact ⟨by assumption,localOk⟩
  · contradiction

private def operands := Node.fold (α := List Node) fun n below =>
  (if n.symbol = some .AssignmentExpression then [n] else []) ++ below.flatten

private theorem operands_eq (x : Node) : operands x =
    (if x.symbol = some .AssignmentExpression then [x] else []) ++
      (x.children.map operands).flatten := by
  cases x <;> unfold operands <;> rw [Node.fold] <;> first | rfl | rw [Supplemental.fold_children]; rfl

private theorem member {x y : Node} (h : AnnexC.occurrence x pos = some y)
    (sym : y.symbol = some .AssignmentExpression) : y ∈ operands x := by
  rw [operands_eq]
  induction pos generalizing x with
  | nil => cases h; simp [sym]
  | cons i pos ih =>
    cases child : x.children[i]? <;> simp [AnnexC.occurrence,child] at h
    apply List.mem_append_right
    refine List.mem_flatten.mpr ⟨_,List.mem_map_of_mem (List.mem_of_getElem? child),?_⟩
    rw [operands_eq]
    exact ih h

private theorem ready {x : Node} (all : ∀ y ∈ operands x, Typed (ctx r) y) :
    Ready (ctx r) x := by
  intro y sub p
  obtain ⟨pos,occ⟩ := sub.descendant
  obtain ⟨_,_,_,rfl⟩ := p.shape
  exact all _ (member occ rfl)

def empty : Parse {} .ArrayLiteral [] [lb,rb] := by
  exact Derivation.call (part := [lb,rb]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.skip (.word rfl .done))) rfl .done

def onlyHoles : Parse {} .ArrayLiteral [] [lb,comma,comma,rb] := by
  exact Derivation.call (part := [lb,comma,comma,rb]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.take (two (rest := [rb]) (.word rfl .done)))) rfl .done

theorem empty_and_holes :
    Typed (ctx r) (root empty) ∧ Typed (ctx r) (root onlyHoles) ∧
    LoopAudit.compile r {} (root onlyHoles) [] {} true =
      .ok (.expr (ArrayLiteralAudit.expression [.elision 2])) := by
  refine ⟨typed (checked r empty rfl rfl rfl rfl) (ready r ?_),
    typed (checked r onlyHoles rfl rfl rfl rfl) (ready r ?_),rfl⟩
  all_goals change ∀ y ∈ ([] : List Node), _; simp

theorem trailing_separator :
    Typed (ctx r) (root trailing) ∧ LoopAudit.compile r {} (root trailing) [] {} true =
      .ok (.expr (ArrayLiteralAudit.expression firstCode)) := by
  refine ⟨typed (checked r trailing rfl rfl rfl rfl) (ready r ?_),rfl⟩
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro path tail
    cases tail <;> exact ⟨{code := .literal .null},rfl,rfl,rfl,rfl⟩
  · change ∀ y ∈ ([] : List Node), _; simp

theorem mixed_operands :
    Input (ctx r) .ArrayLiteral (root mixed) ∧ Typed (ctx r) (root mixed) ∧
      LoopAudit.compile r {} (root mixed) [] {} true =
        .ok (.expr (ArrayLiteralAudit.expression (firstCode ++ restCode))) := by
  have p := checked r mixed rfl rfl rfl rfl
  refine ⟨p,typed p (ready r ?_),rfl⟩
  iterate 3 (refine List.forall_mem_cons.mpr ⟨?_,?_⟩; rotate_left)
  · change ∀ y ∈ ([] : List Node), _; simp
  all_goals
    intro path tail
    cases tail <;> first
      | exact ⟨{code := .literal .null},rfl,rfl,rfl,rfl⟩
      | exact ⟨rhs,rfl,rfl,rfl,rfl⟩

end Checks.ArraySupport
