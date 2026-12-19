module

public import Ecma262.Runtime.Syntax

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.OperatorsAudit
open Grammar

def symbol : BinaryOp → List Nat
  | .pow => [42,42]
  | .mul => [42] | .div => [47] | .rem => [37]
  | .add => [43] | .sub => [45]
  | .shl => [60,60] | .shr => [62,62] | .ushr => [62,62,62]
  | .band => [38] | .bxor => [94] | .bor => [124]

def level : BinaryOp → NT
  | .pow => .ExponentiationExpression
  | .mul | .div | .rem => .MultiplicativeExpression
  | .add | .sub => .AdditiveExpression
  | .shl | .shr | .ushr => .ShiftExpression
  | .band => .BitwiseANDExpression
  | .bxor => .BitwiseXORExpression
  | .bor => .BitwiseORExpression

def updateText (inc : Bool) := if inc then [43,43] else [45,45]

def unaryText : Unary → List Nat
  | .delete => [100,101,108,101,116,101]
  | .void => [118,111,105,100]
  | .typeOf => [116,121,112,101,111,102]
  | .plus => [43] | .minus => [45] | .complement => [126] | .negation => [33]

private def call (nt : NT) (allowIn := false) : Atom :=
  .call nt (if allowIn then [.pass .In,.pass .Yield,.pass .Await]
    else [.pass .Yield,.pass .Await])

private def rule (atoms : List Atom) : Rule := ⟨[],atoms,.always⟩

private def leftRecursive (nt base : NT) (ops : List BinaryOp) (allowIn := false) : List Rule :=
  rule [call base allowIn] :: ops.map fun op =>
    rule [call nt allowIn,.word (symbol op),call base allowIn]

/-- The grammar determines the precedence and association before
operator dispatch. Exponentiation has a recursive right operand and
excludes an unparenthesized unary minus on its left. -/
theorem binary_rules (c : Config) :
    productions c .ExponentiationExpression =
      [rule [call .UnaryExpression],
       rule [call .UpdateExpression,.word (symbol .pow),call .ExponentiationExpression]] ∧
    productions c .MultiplicativeExpression =
      [rule [call .ExponentiationExpression],
       rule [call .MultiplicativeExpression,.call .MultiplicativeOperator [],
         call .ExponentiationExpression]] ∧
    productions c .MultiplicativeOperator =
      [BinaryOp.mul,.div,.rem].map (fun op => rule [.word (symbol op)]) ∧
    productions c .AdditiveExpression =
      leftRecursive .AdditiveExpression .MultiplicativeExpression [.add,.sub] ∧
    productions c .ShiftExpression =
      leftRecursive .ShiftExpression .AdditiveExpression [.shl,.shr,.ushr] ∧
    productions c .BitwiseANDExpression =
      leftRecursive .BitwiseANDExpression .EqualityExpression [.band] true ∧
    productions c .BitwiseXORExpression =
      leftRecursive .BitwiseXORExpression .BitwiseANDExpression [.bxor] true ∧
    productions c .BitwiseORExpression =
      leftRecursive .BitwiseORExpression .BitwiseXORExpression [.bor] true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem compound_rules (c : Config) :
    productions c .AssignmentOperator =
      [BinaryOp.mul,.div,.rem,.add,.sub,.shl,.shr,.ushr,.band,.bxor,.bor,.pow].map
        (fun op => rule [.word (symbol op ++ [61])]) ∧
    rule [call .LeftHandSideExpression,.call .AssignmentOperator [],
      call .AssignmentExpression true] ∈ productions c .AssignmentExpression :=
  ⟨rfl,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩

/-- The no-line-terminator condition is on the two postfix productions
only. It is not an extra check performed after operand evaluation. -/
theorem update_rules (c : Config) :
    productions c .UpdateExpression =
      [rule [call .LeftHandSideExpression],
       rule [call .LeftHandSideExpression,.noLT,.word (updateText true)],
       rule [call .LeftHandSideExpression,.noLT,.word (updateText false)],
       rule [.word (updateText true),call .UnaryExpression],
       rule [.word (updateText false),call .UnaryExpression]] := rfl

theorem unary_rules (c : Config) :
    productions c .UnaryExpression =
      [rule [call .UpdateExpression]] ++
      [Unary.delete,.void,.typeOf,.plus,.minus,.complement,.negation].map
        (fun op => rule [.word (unaryText op),call .UnaryExpression]) ++
      [⟨[(.Await,true)],[.call .CoverAwaitExpressionAndAwaitUsingDeclarationHead [.pass .Yield]],
        .always⟩] := rfl

theorem binary_decoded (op : BinaryOp) :
    Syntax.binaryOp (symbol op) = some op ∧
    Syntax.binaryOp (symbol op ++ [61]).dropLast = some op := by
  cases op <;> exact ⟨rfl,rfl⟩

theorem unary_decoded (op : Unary) : Syntax.unaryOp (unaryText op) = some op := by
  cases op <;> rfl

end Ecma262.Runtime.OperatorsAudit
