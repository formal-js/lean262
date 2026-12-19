module

public import Ecma262.Runtime.DestructuringAudit.Grammar
public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DestructuringAudit
open Grammar ScriptSyntax ReferenceRecords

variable {r : Realm} {opts : Options} {cfg c : Config} {ts : Stream} {ρ : Env}
    {path : List Nat} {tail : Bool} {strict : Bool} {δ : Dispatch}

/-- A lowered pattern piece binds or assigns with the given names and
ContainsExpression, and its denotation runs as `action`. -/
def HasCode (δ : Dispatch) (r : Realm) (binding : Bool) (names : List JSString) (contains : Bool)
    (action : Option EnvId → Value → Effect Unit) : PatternPiece → Prop
  | .binding p =>
    binding = true ∧ p.names = names ∧ p.containsExpression = contains ∧
      ∀ env source, run δ (p.denote r source env) = action env source
  | .assignment p =>
    binding = false ∧ ∀ source, run δ (p.denote r source none) = action none source
  | _ => False

/-- The property list contributes its binding names, followed by the
optional rest identifier. Neither a literal key nor the name of a rest
binding contributes an expression. -/
theorem object_code (binding : Bool) (items : List IR.PatProperty)
    (rest : Option IR.Target) :
    HasCode δ r binding
      (items.flatMap (fun p => p.element.target.names) ++ rest.toList.flatMap IR.Target.names)
      (items.any fun p => p.name.isComputed || p.element.init.isSome ||
        p.element.target.containsExpression)
      (fun env => object δ r strict env (items.map (·.denote r)) (rest.map (·.denote r)))
      (Destructuring.objectCode strict binding items rest) := by
  have run (env : Option EnvId) (source : Value) :
      run δ ((IR.Pattern.object strict items rest).denote r source env) =
        object δ r strict env (items.map (·.denote r)) (rest.map (·.denote r)) source := by
    rw [IR.Pattern.denote,IR.PatProperty.denoteAll_eq,IR.Target.denoteOpt_eq]
    exact run_object_pattern ..
  cases binding
  · exact ⟨rfl,fun _ => run _ _⟩
  · refine ⟨rfl,?_,?_,fun _ _ => run _ _⟩
    · simp only [IR.Pattern.names,IR.PatProperty.namesAll_eq,IR.Target.namesOpt_eq]
    · simp only [IR.Pattern.containsExpression,IR.PatProperty.containsAny_eq,
        IR.PatElement.containsExpression_eq,Bool.or_assoc]

theorem array_code (binding : Bool) (items : List IR.PatEntry) (trailing : Nat)
    (rest : Option IR.Target) :
    HasCode δ r binding
      (items.flatMap (fun p => p.element.target.names) ++ rest.toList.flatMap IR.Target.names)
      (items.any (fun p => p.element.init.isSome || p.element.target.containsExpression) ||
       rest.any IR.Target.containsExpression)
      (fun env => arrayEffect δ r strict env (items.map (·.denote r)) trailing (rest.map (·.denote r)))
      (Destructuring.arrayCode strict binding items trailing rest) := by
  have run (env : Option EnvId) (source : Value) :
      run δ ((IR.Pattern.array strict items trailing rest).denote r source env) =
        arrayEffect δ r strict env (items.map (·.denote r)) trailing (rest.map (·.denote r)) source := by
    rw [IR.Pattern.denote,IR.PatEntry.denoteAll_eq,IR.Target.denoteOpt_eq]
    exact run_array_pattern ..
  cases binding
  · exact ⟨rfl,fun _ => run _ _⟩
  · refine ⟨rfl,?_,?_,fun _ _ => run _ _⟩
    · simp only [IR.Pattern.names,IR.PatEntry.namesAll_eq,IR.Target.namesOpt_eq]
    · simp only [IR.Pattern.containsExpression,IR.PatEntry.containsAny_eq,
        IR.PatElement.containsExpression_eq,IR.Target.containsOpt_eq]

/-- Nested object or array assignment targets that request a supplemental
parse must use precisely their matched span and propagated parameters. -/
theorem nested_request (left : Node) (lhs : left.symbol = some .LeftHandSideExpression)
    (pattern : isDestructuring left = true) :
    Supplemental.request (.production .DestructuringAssignmentTarget ts ρ [left]) =
      some ⟨0,left,.AssignmentPattern,arrowArgs ρ⟩ := by
  simp [Supplemental.request,Supplemental.assignmentRequest,Supplemental.assignmentContext,
    lhs,pattern]

theorem nested_early_errors (left : Node) (lhs : left.symbol = some .AssignmentPattern) (dots : Node)
    (moduleGoal web : Bool) :
    let t := Node.production .DestructuringAssignmentTarget ts ρ [left]
    validExpressionNode strict moduleGoal web t = true ∧
    validExpressionNode strict moduleGoal web (.production .AssignmentRestProperty ts ρ [dots,t]) =
      false ∧
    validExpressionNode strict moduleGoal web (.production .AssignmentRestElement ts ρ [dots,t]) =
      true := by
  simp [validExpressionNode,ExpressionErrors.pattern,validLeftHandSide,lhs]

theorem simple_required (left : Node) (lhs : left.symbol = some .LeftHandSideExpression)
    (ordinary : isDestructuring left = false) (moduleGoal web : Bool) :
    validExpressionNode strict moduleGoal web
        (.production .DestructuringAssignmentTarget ts ρ [left]) = true ↔
      assignmentTargetType strict web left = .simple := by
  simp [validExpressionNode,ExpressionErrors.pattern,lhs,ordinary]

def assignmentTree (span : Stream) (env : Env) (left : Node) (op : Stream) (right : Node) :=
  Node.production .AssignmentExpression span env [left,.terminal op,right]

private theorem assignment_symbol (p : Parse c .AssignmentPattern args tokens) :
    (root p).symbol = some .AssignmentPattern := by
  cases p with
  | call _ _ _ _ next => cases next; rfl

/-- A supplemental AssignmentPattern parse of the exact cover, along
with all recursive replacements in that pattern and the RHS, discharges
the assignment's refinement obligation. -/
theorem refined_assignment {left right pattern rhs : Node} {op : Stream}
    (lhs : left.symbol = some .LeftHandSideExpression) (destruct : isDestructuring left = true)
    (word : spelling op = [61]) (value : right.symbol = some .AssignmentExpression)
    (parsed : Parse c .AssignmentPattern (arrowArgs ρ) left.span)
    (cover : FullyRefines c (root parsed) pattern) (next : FullyRefines c right rhs) :
    FullyRefines c (assignmentTree ts ρ left op right) (assignmentTree ts ρ pattern op rhs) ∧
    pattern.symbol = some .AssignmentPattern := by
  have sym := cover.refines.symbol.symm.trans (assignment_symbol parsed)
  refine ⟨⟨?_,?_⟩,sym⟩
  · refine Refines.assignment (before := []) (after := [.terminal op,right]) left lhs ?_
      parsed cover.refines (.cons .unchanged (.cons next.refines .nil))
    simp [Supplemental.assignmentContext,lhs,destruct,Supplemental.terminal,
      show (Node.terminal op).symbol = none by rfl,
      Node.text,Node.span,word,value]
  · rw [Supplemental.complete_iff]
    constructor
    · simp [assignmentTree,Supplemental.request,Supplemental.assignmentRequest,
        Supplemental.assignmentContext,sym]
    · simp only [assignmentTree,Node.children,List.forall_mem_cons,List.not_mem_nil]
      exact ⟨cover.complete,rfl,next.complete,fun _ h => h.elim⟩

theorem assignment_run {pattern rhs : Node} {op : Stream} {p : IR.Pattern}
    {x : Syntax.Expr}
    (sym : pattern.symbol = some .AssignmentPattern)
    (word : spelling op = [61])
    (lhs : pattern.fold (compileNode r opts) (0 :: path) cfg false = .ok (.pattern (.assignment p)))
    (right : rhs.fold (compileNode r opts) (2 :: path) cfg false = .ok (.expr x)) :
    ∃ y : Syntax.Expr,
      (assignmentTree ts ρ pattern op rhs).fold (compileNode r opts) path cfg tail = .ok (.expr y) ∧
      run δ (y.eval r) = followed (evaluateValue δ r (x.eval r)) fun source =>
        followed (run δ (p.denote r source none)) fun _ => success (.value source) := by
  refine ⟨_,assignment_bridge (p := p) (rhs := x) ?_ ?_,assignment_expression ..⟩
  · have terminal : (Node.terminal op).fold (compileNode r opts) (1 :: path) cfg false =
        .ok (.word [61]) := by
      change Except.ok (Piece.word (spelling op)) = _
      rw [word]
    have pos (i : Nat) : Tail.child .AssignmentExpression [pattern,.terminal op,rhs] i = false := by
      simp [Tail.child]
      split <;> rfl
    simp only [children,Node.foldChildren,List.zipIdx_nil,List.zipIdx_cons,List.mapM_cons,
      List.mapM_nil,Nat.reduceAdd,pos,Bool.and_false,Bool.false_and,lhs,right,terminal]
    rfl
  · simp [validExpressionNode,ExpressionErrors.validAssignment,sym,Supplemental.terminal,
      show (Node.terminal op).symbol = none by rfl,Node.text,Node.span,word]

end Ecma262.Runtime.DestructuringAudit
