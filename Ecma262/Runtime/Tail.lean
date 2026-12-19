module

public import Ecma262.Grammar.Tree

@[expose] public section

namespace Ecma262.Runtime.Tail
open Grammar

/-- A using declaration in a nested statement is local to that statement. -/
def containsUsing (tree : Node) : Bool :=
  tree.fold fun n sub => match n.symbol with
    | some .UsingDeclaration | some .AwaitUsingDeclaration => true
    | some .StatementList | some .StatementListItem | some .Declaration
    | some .LexicalDeclaration => sub.any id
    | _ => false

def functionRoot (strict : Bool) (body : Node) : Bool :=
  (body.symbol == some .FunctionBody || body.symbol == some .ConciseBody) && strict

/-- How `child` treats the children of a nonterminal. `child` dispatches on
this small type: `ChildKind.of nt` is a closed term for each node, which the
kernel evaluates once per nonterminal. -/
inductive ChildKind where
  | none | statementList | single | statementListChild | returnStatement | statement | forInOf
  | last | always | conciseBody | conditional | parenthesized

@[simp] def ChildKind.of : NT → ChildKind
  | .StatementList => .statementList
  | .FunctionBody | .FunctionStatementList | .StatementListItem | .Statement | .BlockStatement
  | .BreakableStatement | .IterationStatement | .ExpressionBody => .single
  | .Block | .CaseClause | .DefaultClause => .statementListChild
  | .ReturnStatement => .returnStatement
  | .IfStatement | .WhileStatement | .DoWhileStatement | .ForStatement | .WithStatement => .statement
  | .ForInOfStatement => .forInOf
  | .LabelledStatement | .LabelledItem | .TryStatement | .Catch | .Finally
  | .SwitchStatement | .OptionalExpression => .last
  | .CaseBlock | .CaseClauses => .always
  | .ConciseBody => .conciseBody
  | .Expression | .LogicalANDExpression | .LogicalORExpression | .CoalesceExpression => .last
  | .ConditionalExpression => .conditional
  | .ParenthesizedExpression | .CoverParenthesizedExpressionAndArrowParameterList => .parenthesized
  | .AssignmentExpression | .ShortCircuitExpression | .BitwiseORExpression
  | .BitwiseXORExpression | .BitwiseANDExpression | .EqualityExpression | .RelationalExpression
  | .ShiftExpression | .AdditiveExpression | .MultiplicativeExpression | .ExponentiationExpression
  | .UnaryExpression | .UpdateExpression | .LeftHandSideExpression | .NewExpression
  | .MemberExpression | .PrimaryExpression | .CallExpression => .single
  | _ => .none

/-- Propagate the tail-position query from the nearest ordinary function
or arrow body. The index counts terminals too. Calls on the left of a
further access or invocation never inherit the outer call's position. -/
def child (nt : NT) (children : List Node) (i : Nat) : Bool := Id.run do
  let some item := children[i]? | return false
  let last := i + 1 == children.length
  match ChildKind.of nt with
  | .statementList =>
    if let [previous,_] := children then return i == 0 || !containsUsing previous
    return true
  | .single => return children.length == 1
  | .statementListChild => return item.symbol == some .StatementList
  | .returnStatement => return item.symbol == some .Expression
  | .statement => return item.symbol == some .Statement
  | .forInOf =>
    return item.symbol == some .Statement && children.any fun n => match n with
      | .terminal _ => n.text == [105,110]
      | _ => false
  | .last => return last
  | .always => return true
  | .conciseBody => return item.symbol == some .FunctionBody || item.symbol == some .ExpressionBody
  | .conditional => return children.length == 1 || i == 2 || i == 4
  | .parenthesized => return i == 1 && children.length == 3
  | .none => return false

theorem no_tail_arguments (xs : List Node) (i : Nat) : child .Arguments xs i = false := by
  simp [child]
  split <;> rfl

theorem no_tail_assignment (x op y : Node) : child .AssignmentExpression [x,op,y] 2 = false := rfl

theorem tail_finally (kw block handler finalizer : Node) :
    child .TryStatement [kw,block,handler,finalizer] 1 = false ∧
    child .TryStatement [kw,block,handler,finalizer] 2 = false ∧
    child .TryStatement [kw,block,handler,finalizer] 3 = true := ⟨rfl,rfl,rfl⟩

theorem disposal_precludes_tail (prior last : Node) (h : containsUsing prior = true) :
    child .StatementList [prior,last] 1 = false := by simp [child,h]

end Ecma262.Runtime.Tail
