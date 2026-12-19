import Ecma262.Runtime.ExpressionCoverage.Patterns
import Checks.AssignmentAudit

namespace Checks.PatternSupport
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ExpressionCoverage
open Grammar.ASI Patterns
open Checks.ClassSyntax (MatchNT binding eqToken left right className)
open Checks.PatternAudit (lb rb thisT thisRhs arrayLhs comma dots replaceArray emptyPattern rhs)
open Checks.AssignmentAudit (bare)
open Checks.CallAudit (evalToken)

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def ctx (r : Realm) : Context := ⟨r,{}, {}, {}⟩
variable (r : Realm)

private theorem checked (d : Parse {} .AssignmentPattern [] ts)
    (step : FullyRefines {} (root d) t) (same : restoreSpans [] t = t)
    (mode : hasUseStrictDirective t = false)
    (ok : validExpressions {} (ctx r).web t = .ok ()) : Input (ctx r) .AssignmentPattern t := by
  refine ⟨same ▸ (Assignment.before_parse d).retained step.refines [],step.complete,?_⟩
  intro path y strict whereIs query
  simp only [validExpressions,ExpressionErrors.check,Supplemental.normalize_complete step.complete,
    step.complete,ite_true,mode] at ok
  have localOk := AnnexC.checked_at ok whereIs query
  split at localOk
  · exact ⟨by assumption,localOk⟩
  · contradiction

def arrayTokens := [lb,comma,dots,lb,rb,rb]

def array : Parse {} .AssignmentPattern [] arrayTokens := by
  refine Derivation.call (part := arrayTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  firstRule arrayTokens
  refine .word (t := lb) rfl (.take ?_)
  refine Derivation.call (part := [comma]) (ts := [dots,lb,rb,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl .done) rfl (.take ?_)
  refine Derivation.call (part := [dots,lb,rb]) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl ?_) rfl (.word rfl .done)
  prefixRule [lb,rb] leaving [rb]
  exact arrayLhs (rest := [rb]) .done

def resolved := replaceArray (root array)

theorem nested_refines : FullyRefines {} (root array) resolved := by
  refine ⟨.production (.cons (.production (.cons .unchanged
    (.cons .unchanged (.cons (.production (.cons .unchanged (.cons ?_ .nil)))
      (.cons .unchanged .nil))))) .nil),rfl⟩
  exact .assignment (nt := .DestructuringAssignmentTarget) (before := []) (after := [])
    _ rfl rfl Checks.PatternAudit.pattern .unchanged .nil

theorem nested_rest :
    fullyRefined (root array) = false ∧ Input (ctx r) .AssignmentPattern resolved ∧
    Assignment.Pattern (ctx r) resolved ∧ LoopAudit.compile r {} resolved [] {} false =
      .ok (.pattern (.assignment (.array false [] 1 (some (.assignment emptyPattern))))) := by
  have p := checked r array nested_refines rfl rfl rfl
  refine ⟨rfl,p,of_ready p ?_,rfl⟩
  intro y pos k m sub
  obtain ⟨_,_,_,rfl⟩ := sub.shape
  have occurs := pos.position.contains (k := k) rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;> contradiction

def objectTokens := [left,binding,eqToken,thisT,comma,dots,evalToken,right]

def object : Parse {} .AssignmentPattern [] objectTokens := by
  firstRule objectTokens
  refine Derivation.call (part := objectTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) (.word (t := left) rfl ?_) rfl .done
  refine Derivation.call (part := [binding,eqToken,thisT]) (ts := [comma,dots,evalToken,right])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl ?_)
  · prefixRule [binding,eqToken,thisT] leaving [comma,dots,evalToken,right]
    refine Derivation.call (part := [binding]) (ts := [eqToken,thisT,comma,dots,evalToken,right])
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.take ?_)
    · refine Derivation.call (part := [binding]) (ts := [eqToken,thisT,comma,dots,evalToken,right])
        (r := ⟨[],_,.exclude ReservedWord⟩) (.head _) (by simp) (.token (t := binding) ?_ .done) rfl .done
      exact Checks.ASI.SourceCheck.letter 67 rfl .done
    · prefixRule [eqToken,thisT] leaving [comma,dots,evalToken,right]
      exact .word rfl (thisRhs (rest := [comma,dots,evalToken,right]) .done)
  · refine Derivation.call (part := [dots,evalToken]) (ts := [right]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.word rfl ?_) rfl (.word rfl .done)
    prefixRule [evalToken] leaving [right]
    exact bare (rest := [right]) .done

private def required : List NT := [.LeftHandSideExpression,.AssignmentExpression]

private def sites := Node.fold (α := List Node) fun n below =>
  (if n.symbol.any required.contains then [n] else []) ++ below.flatten

private theorem sites_eq (x : Node) : sites x =
    (if x.symbol.any required.contains then [x] else []) ++
      (x.children.map sites).flatten := by
  cases x <;> unfold sites <;> rw [Node.fold] <;> first | rfl | rw [Supplemental.fold_children]; rfl

private theorem site {x y : Node} (h : AnnexC.occurrence x pos = some y)
    (sym : y.symbol = some j) (m : j ∈ required) : y ∈ sites x := by
  rw [sites_eq]
  induction pos generalizing x with
  | nil =>
    cases h
    apply List.mem_append_left
    simp [sym,m]
  | cons i pos ih =>
    cases child : x.children[i]? <;> simp [AnnexC.occurrence,child] at h
    apply List.mem_append_right
    refine List.mem_flatten.mpr ⟨_,List.mem_map_of_mem (List.mem_of_getElem? child),?_⟩
    rw [sites_eq]
    exact ih h

private theorem ready {x : Node} (proof : ∀ y ∈ sites x, Typed (ctx r) y) : Ready (ctx r) x := by
  intro y sub k m p
  obtain ⟨pos,occ⟩ := sub.position
  obtain ⟨_,_,_,rfl⟩ := p.shape
  exact proof _ (site occ rfl m)

def evalId := Syntax.identifierExpr false (lit "eval").val
def cId := Syntax.identifierExpr false className.val

def objectCode : IR.Pattern :=
  .object false [.mk (.text className) (.mk (Destructuring.expressionTarget cId) (some rhs.code))]
    (some (Destructuring.expressionTarget evalId))

/-- A shorthand default and an ordinary rest target. In strict mode
the same rest target is a forbidden assignment to eval. -/
theorem shorthand_rest :
    let t := root object
    Input (ctx r) .AssignmentPattern t ∧ Assignment.Pattern (ctx r) t ∧
      LoopAudit.compile r {} t [] {} false = .ok (.pattern (.assignment objectCode)) ∧
      validExpressions {strict := true} false t = .error .syntaxError := by
  have p := checked r object (t := root object) ⟨.unchanged,rfl⟩ rfl rfl rfl
  refine ⟨p,of_ready p (ready r ?_),rfl,rfl⟩
  iterate 3 (refine List.forall_mem_cons.mpr ⟨?_,?_⟩; rotate_left)
  · change ∀ y ∈ ([] : List Node), _; simp
  all_goals
    intro path tail
    cases tail <;> first
      | exact ⟨rhs,rfl,rfl,rfl,rfl⟩
      | exact ⟨evalId,rfl,rfl,rfl,rfl⟩

/-- Replacing the array rest with object rest is forbidden, even
though it uses the same target grammar and the refinement succeeds. -/
theorem reject_nested_property :
    let t := replaceArray (root Checks.PatternAudit.restProperty)
    FullyRefines {} (root Checks.PatternAudit.restProperty) t ∧
      ¬ Input (ctx r) .AssignmentRestProperty t := by
  refine ⟨Checks.PatternAudit.rest_refinements.1,?_⟩
  intro p
  have bad := p.valid.here.1
  contradiction

def colon : Token := {text := [58]}
def computedTokens := [left,lb,thisT,rb,colon,evalToken,right]

def computed : Parse {} .AssignmentPattern [] computedTokens := by
  firstRule computedTokens
  refine Derivation.call (part := computedTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (.word (t := left) rfl ?_) rfl .done
  refine Derivation.call (part := [lb,thisT,rb,colon,evalToken]) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.skip (.word rfl .done))
  refine Derivation.call (part := [lb,thisT,rb,colon,evalToken]) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := [lb,thisT,rb]) (ts := [colon,evalToken,right]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl (.word rfl ?_)
  · prefixRule [lb,thisT,rb] leaving [colon,evalToken,right]
    exact .word rfl (thisRhs (rest := [rb,colon,evalToken,right]) (.word rfl .done))
  · prefixRule [evalToken] leaving [right]
    refine Derivation.call (part := [evalToken]) (ts := [right]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl (.skip .done)
    exact bare (rest := [right]) .done

theorem computed_key :
    let t := root computed
    Input (ctx r) .AssignmentPattern t ∧ Assignment.Pattern (ctx r) t ∧
      LoopAudit.compile r {} t [] {} false = .ok (.pattern (.assignment
        (.object false [.mk (.computed rhs.code) (.mk (Destructuring.expressionTarget evalId) none)]
          none))) := by
  have p := checked r computed (t := root computed) ⟨.unchanged,rfl⟩ rfl rfl rfl
  refine ⟨p,of_ready p (ready r ?_),rfl⟩
  iterate 3 (refine List.forall_mem_cons.mpr ⟨?_,?_⟩; rotate_left)
  · change ∀ y ∈ ([] : List Node), _; simp
  all_goals
    intro path tail
    cases tail <;> first
      | exact ⟨rhs,rfl,rfl,rfl,rfl⟩
      | exact ⟨evalId,rfl,rfl,rfl,rfl⟩

end Checks.PatternSupport
