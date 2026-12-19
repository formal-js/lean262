module

public import Ecma262.Runtime.Script

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SyntaxCoverage
open Grammar
open Syntax (Expr Part Translation)
open ScriptSyntax (Piece)

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

/-- The expression branch of ScriptSyntax.translateBody, given the
results for its immediate children. The guard is included so deleting
a production from the dispatch table invalidates the coverage proof. -/
def dispatch (r : Realm) (cfg : Config) (opts : ScriptSyntax.Options) (tail : Bool)
    (nt : NT) (parts : List Piece) : Translation Piece := do
  if Syntax.expressionProduction nt then
    return ScriptSyntax.ofPart (← Syntax.production r cfg opts.legacyCallTargets nt
      (← parts.mapM ScriptSyntax.toPart) tail)
  ScriptSyntax.production r cfg opts nt parts

/-- Success requires an expression of the correct output sort. An error
of any kind (including outsideFragment's unsupported case) fails it. -/
def accepts (r : Realm) (cfg : Config) (opts : ScriptSyntax.Options) (tail : Bool)
    (nt : NT) (parts : List Piece) : Prop :=
  ∃ x, dispatch r cfg opts tail nt parts = .ok (.expr x)

/-- MultiplicativeOperator and AssignmentOperator are themselves
nonterminals. Every alternative must first compile to its actual word
before we can consume it as an infix operator. -/
def operatorWord (r : Realm) (cfg : Config) (opts : ScriptSyntax.Options) (tail : Bool)
    (nt op : NT) (x y : Expr) (atoms : List Atom) : Prop :=
  match atoms with
  | [.word word] =>
    dispatch r cfg opts false op [.word word] = .ok (.word word) ∧
    accepts r cfg opts tail nt [.expr x,.word word,.expr y]
  | _ => False

/-- One compositional obligation per grammar alternative. Operands are
arbitrary already translated child expressions. Lookahead and noLT do
not produce child nodes. Unrecognized right-hand sides fail the proof. -/
def operatorRule (r : Realm) (cfg : Config) (opts : ScriptSyntax.Options) (tail : Bool)
    (nt : NT) (x y z : Expr) (p : JSString) (atoms : List Atom) : Prop :=
  let test := accepts r cfg opts tail nt
  match atoms with
  | [.call ..] => test [.expr x]
  | [.word op,.call ..] => test [.word op,.expr x]
  | [.call ..,.noLT,.word op] => test [.expr x,.word op]
  | [.call ..,.word op,.call ..] => test [.expr x,.word op,.expr y]
  | [.token .PrivateIdentifier _,.word op,.call ..] =>
      test [.part (.name p true),.word op,.expr y]
  | [.call ..,.call op _,.call ..] =>
      (productions cfg op).isEmpty = false ∧
      ∀ rule ∈ productions cfg op, operatorWord r cfg opts tail nt op x y rule.rhs
  | [.call ..,.word q,.call ..,.word colon,.call ..] =>
      test [.expr x,.word q,.expr y,.word colon,.expr z]
  | _ => False

def binaryLevels : List NT :=
  [.ExponentiationExpression,.MultiplicativeExpression,.AdditiveExpression,.ShiftExpression,
   .RelationalExpression,.EqualityExpression,.BitwiseANDExpression,.BitwiseXORExpression,
   .BitwiseORExpression,.LogicalANDExpression,.LogicalORExpression,.CoalesceExpression,
   .CoalesceExpressionHead,.ShortCircuitExpression,.ConditionalExpression,.Expression]

variable (r : Realm) (cfg : Config) (opts : ScriptSyntax.Options) (tail : Bool)
  (x y z : Expr) (p : JSString)

local macro "enumerateRules" : tactic =>
  `(tactic| repeat' first
    | exact ⟨_,rfl⟩
    | exact ⟨rfl,_,rfl⟩
    | refine And.intro rfl ?_
    | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    | exact List.forall_mem_nil _)

/-- All productions from exponentiation through the conditional operator
and both comma-expression alternatives. No operand is assumed pure. -/
theorem binary :
    ∀ nt ∈ binaryLevels, ∀ rule ∈ productions cfg nt,
      operatorRule r cfg opts tail nt x y z p rule.rhs := by
  enumerateRules

/-- The simple-target case covers every assignment operator, including
logical assignments. Pattern replacement is a separate production path. -/
theorem assignment :
    ∀ rule ∈ productions cfg .AssignmentExpression,
      operatorRule r cfg opts tail .AssignmentExpression {x with target := .simple} y z p rule.rhs := by
  enumerateRules

theorem update :
    ∀ rule ∈ productions cfg .UpdateExpression,
      operatorRule r cfg opts tail .UpdateExpression {x with target := .simple} y z p rule.rhs := by
  enumerateRules

theorem unary :
    ∀ rule ∈ productions cfg .UnaryExpression,
      operatorRule r cfg opts tail .UnaryExpression
        {x with privateRef := false, identifier := none, oversizedIdentifier := none} y z p rule.rhs := by
  enumerateRules
  cases cfg with
  | mk _ _ strict _ _ _ => cases strict <;> exact ⟨_,rfl⟩

end Ecma262.Runtime.SyntaxCoverage
