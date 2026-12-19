module

public import Ecma262.Runtime.Syntax

@[expose] public section

namespace Ecma262.Runtime.LogicalAudit
open Grammar

/-- The three-token forms, counting each subexpression as a single child. -/
inductive Binary where
  | logic (op : Logical)
  | store (op : Logical)
  | pair

def symbol : Logical → List Nat
  | .and => [38,38]
  | .or => [124,124]
  | .coalesce => [63,63]

def Binary.text : Binary → List Nat
  | .logic op => symbol op
  | .store op => symbol op ++ [61]
  | .pair => [44]

def Binary.goal : Binary → NT
  | .logic .and => .LogicalANDExpression
  | .logic .or => .LogicalORExpression
  | .logic .coalesce => .CoalesceExpression
  | .store _ => .AssignmentExpression
  | .pair => .Expression

def Binary.left : Binary → NT
  | .logic .coalesce => .CoalesceExpressionHead
  | .store _ => .LeftHandSideExpression
  | b => b.goal

def Binary.right : Binary → NT
  | .logic .or => .LogicalANDExpression
  | .logic _ => .BitwiseORExpression
  | _ => .AssignmentExpression

def params : List Argument := [.pass .In,.pass .Yield,.pass .Await]

def Binary.leftParams : Binary → List Argument
  | .store _ => [.pass .Yield,.pass .Await]
  | _ => params

def Binary.rule (b : Binary) : Rule :=
  ⟨[],[.call b.left b.leftParams,.word b.text,.call b.right params],.always⟩

def conditionalRule : Rule :=
  ⟨[],[.call .ShortCircuitExpression params,.word [63],
       .call .AssignmentExpression [.on .In,.pass .Yield,.pass .Await],.word [58],
       .call .AssignmentExpression params],.always⟩

def pass (nt : NT) : Rule := ⟨[],[.call nt params],.always⟩

/-- Includes the distinct coalescing head and the forced +In parameter of
the true arm. Logical assignments take a LeftHandSideExpression. -/
theorem rules (c : Config) :
    productions c .LogicalANDExpression =
      [pass .BitwiseORExpression,(Binary.logic .and).rule] ∧
    productions c .LogicalORExpression =
      [pass .LogicalANDExpression,(Binary.logic .or).rule] ∧
    productions c .CoalesceExpression = [(Binary.logic .coalesce).rule] ∧
    productions c .CoalesceExpressionHead =
      [pass .CoalesceExpression,pass .BitwiseORExpression] ∧
    productions c .ShortCircuitExpression =
      [pass .LogicalORExpression,pass .CoalesceExpression] ∧
    productions c .ConditionalExpression =
      [pass .ShortCircuitExpression,conditionalRule] ∧
    productions c .Expression =
      [pass .AssignmentExpression,Binary.pair.rule] ∧
    (productions c .AssignmentExpression).drop 6 =
      [(Binary.store .and).rule,(Binary.store .or).rule,(Binary.store .coalesce).rule] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Binary.member (c : Config) (b : Binary) : b.rule ∈ productions c b.goal := by
  rcases b with (_|_|_)|(_|_|_)|_
  all_goals repeat first | exact List.Mem.head _ | apply List.Mem.tail

/-- This inversion uses the actual derivation. In particular, the
operator spelling comes from its token and cannot be chosen by the compiler. -/
theorem Binary.forest {c : Config} {ρ : Env} {ts rest : Stream} {b : Binary}
    (d : Derivation c (productions c) ρ b.rule.rhs ts rest) :
    ∃ lhs rhs op, d.forest = [lhs,.terminal op,rhs] ∧ spelling op = b.text ∧
      lhs.symbol = some b.left ∧ rhs.symbol = some b.right := by
  change Derivation _ _ _ [.call b.left b.leftParams,.word b.text,.call b.right params] _ _ at d
  cases d with
  | call _ _ _ _ next =>
    cases next with
    | word eq next =>
      cases next with
      | call _ _ _ _ next =>
        cases next
        exact ⟨_,_,_,rfl,by simpa [spelling] using eq,rfl,rfl⟩

theorem conditional_forest {c : Config} {ρ : Env} {ts rest : Stream}
    (d : Derivation c (productions c) ρ conditionalRule.rhs ts rest) :
    ∃ test yes no q s, d.forest = [test,.terminal q,yes,.terminal s,no] ∧
      spelling q = [63] ∧ spelling s = [58] ∧ test.symbol = some .ShortCircuitExpression ∧
      yes.symbol = some .AssignmentExpression ∧ no.symbol = some .AssignmentExpression := by
  unfold conditionalRule at d
  cases d with
  | call _ _ _ _ next =>
    cases next with
    | word a next =>
      cases next with
      | call _ _ _ _ next =>
        cases next with
        | word b next =>
          cases next with
          | call _ _ _ _ next =>
            cases next
            exact ⟨_,_,_,_,_,rfl,by simpa [spelling] using a,by simpa [spelling] using b,
              rfl,rfl,rfl⟩

theorem logical_target {ts op : Stream} {ρ : Env} {lhs rhs : Node} {l : Logical}
    (word : spelling op = (Binary.store l).text)
    (left : lhs.symbol = some .LeftHandSideExpression) (strict moduleGoal web : Bool) :
    validExpressionNode strict moduleGoal web
      (.production .AssignmentExpression ts ρ [lhs,.terminal op,rhs]) =
        (assignmentTargetType strict web lhs == .simple) := by
  have plain : Supplemental.terminal (.terminal op) [61] = false := by
    change (true && spelling op == [61]) = false
    rw [word]
    cases l <;> rfl
  simp only [validExpressionNode,ExpressionErrors.validAssignment,plain,left]
  rfl

/-- Operator results expose a value and clear assignment and naming metadata. -/
def valueExpr (c : IR.Code) : Syntax.Expr :=
  {code := c}

def Binary.code (x y : Syntax.Expr) : Binary → IR.Code
  | .logic op => .logical x.code op y.code
  | .store op => .logicalAssign x.code x.assignedName op y.code
  | .pair => .comma x.code y.code

def Binary.program (r : Realm) (x y : Syntax.Expr) : Binary → Program Value
  | .logic op => logicalExpression r (x.eval r) op (y.eval r)
  | .store op => logicalAssign r (x.eval r) x.assignedName op (y.rhs r)
  | .pair => comma r (x.eval r) (y.eval r)

/-- The evaluation of the lowered operator is the operator applied to the
evaluations of the operands. -/
theorem Binary.eval_code (r : Realm) (x y : Syntax.Expr) (b : Binary) :
    (valueExpr (b.code x y)).eval r = (do return .value (← b.program r x y)) := by
  cases b <;> rfl

def Binary.allowed (x : Syntax.Expr) : Binary → Bool
  | .store _ => x.target == .simple
  | _ => true

theorem binary_translation (r : Realm) (c : Config) (legacy tail : Bool)
    (x y : Syntax.Expr) (b : Binary) :
    Syntax.production r c legacy b.goal [.expression x,.word b.text,.expression y] tail =
      if b.allowed x then .ok (.expression (valueExpr (b.code x y)))
      else .error .syntaxError := by
  rcases b with (_|_|_)|(_|_|_)|_
  all_goals first | rfl | (rcases x with ⟨_,(_|_|_),_⟩ <;> rfl)

theorem conditional_translation (r : Realm) (c : Config) (legacy tail : Bool)
    (x y z : Syntax.Expr) :
    Syntax.production r c legacy .ConditionalExpression
      [.expression x,.word [63],.expression y,.word [58],.expression z] tail =
      .ok (.expression (valueExpr (.conditional x.code y.code z.code))) := rfl

end Ecma262.Runtime.LogicalAudit
