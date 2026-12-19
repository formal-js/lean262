import Ecma262.Grammar.ExpressionErrors
import Checks.Refinement
import Checks.Classes

namespace Checks.ExpressionErrors
open Ecma262 Ecma262.Grammar
open Checks.Classes (prod word identifier privateId)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def importWord : Token := {text := [105,109,112,111,114,116]}
def period : Token := {text := [46]}
def metaWord : Token := {text := [109,101,116,97]}
def importMeta : Parse {} .ImportMeta [] [importWord,period,metaWord] := by
  refine Derivation.call (part := [importWord,period,metaWord]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact .word (t := importWord) rfl (.word (t := period) rfl (.word (t := metaWord) rfl .done))

theorem module_only (strict webCompat : Bool) :
    validExpressionNode strict false webCompat (root importMeta) = false ∧
    validExpressionNode strict true webCompat (root importMeta) = true ∧
    validExpressions {} webCompat (root importMeta) = .error .syntaxError ∧
    validExpressions {moduleGoal := true} webCompat (root importMeta) = .ok () :=
  ⟨rfl,rfl,rfl,rfl⟩

def questionDot : Token := {text := [63,46]}
def ticks : Token := {text := [96,96]}

def optionalTemplate : Parse {} .OptionalChain [] [questionDot,ticks] := by
  refine Derivation.call (part := [questionDot,ticks]) (ts := [])
    (r := ⟨[],[.word [63,46],.call .TemplateLiteral [.pass .Yield,.pass .Await,.on .Tagged]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    (by simp) (.word (t := questionDot) rfl ?_) rfl .done
  refine Derivation.call (part := [ticks]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.token (t := ticks) ?_ .done) rfl .done
  refine Derivation.call (part := input ticks.text) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact .chars (ps := [96]) (ts := input [96]) rfl (.skip (.chars (ps := [96]) (ts := []) rfl .done))

theorem optional_tagged_template (strict moduleGoal webCompat : Bool) :
    validExpressionNode strict moduleGoal webCompat (root optionalTemplate) = false ∧
    validExpressions {} webCompat (root optionalTemplate) = .error .syntaxError :=
  ⟨rfl,rfl⟩

theorem continued_template (previous : Node) (ts : Stream) (env : Env) (parts : List Node)
    (moduleGoal : Bool) :
    validLeftHandSide moduleGoal (prod .OptionalChain
      [previous,.production .TemplateLiteral ts env parts]) = false := by rfl

def tokenName (id : Node) := Node.token .IdentifierName {text := id.span.flatMap Token.text} [id]

def ref (id : Node) :=
  prod .IdentifierReference [prod .Identifier [tokenName id]]

def lhsOf (member : Node) := prod .LeftHandSideExpression [prod .NewExpression [member]]
def asLhs (id : Node) := lhsOf (prod .MemberExpression [prod .PrimaryExpression [ref id]])

def x := asLhs (identifier [120])
def escapedEval := asLhs (identifier [92,117,48,48,54,53] [118,97,108])
def argumentsRef := asLhs (identifier [97] [114,103,117,109,101,110,116,115])

def parenthesize (x : Node) := lhsOf (prod .MemberExpression [prod .PrimaryExpression [
  prod .ParenthesizedExpression [word [40],prod .Expression [x],word [41]]]])

theorem escaped_and_grouped :
    assignmentTargetType true true escapedEval = .invalid ∧
    assignmentTargetType false false escapedEval = .simple ∧
    assignmentTargetType true false argumentsRef = .invalid ∧
    assignmentTargetType true false (parenthesize x) = .simple ∧
    isIdentifierRef x = true ∧ isIdentifierRef (parenthesize x) = false ∧
    validDeleteOperand true (parenthesize (parenthesize x)) = false ∧
    validDeleteOperand false (parenthesize (parenthesize x)) = true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def callExpr := prod .CallExpression [root Checks.Refinement.ordinaryCall]
def call := prod .LeftHandSideExpression [callExpr]
def assignment (lhs op : Node) := prod .AssignmentExpression [lhs,op,prod .AssignmentExpression [x]]

theorem call_compatibility :
    assignmentTargetType false true call = .webCompat ∧
    assignmentTargetType false true (normalizeEquivalentCovers call) = .webCompat ∧
    assignmentTargetType true true call = .invalid ∧
    assignmentTargetType false false call = .invalid ∧
    validExpressionNode false false true (assignment call (word [61])) = true ∧
    validExpressionNode false false true (assignment call (prod .AssignmentOperator [word [43,61]])) = true ∧
    validExpressionNode false false true (assignment call (word [63,63,61])) = false ∧
    validExpressionNode false false true (assignment call (word [38,38,61])) = false ∧
    validExpressionNode false false true (assignment call (word [124,124,61])) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem web_compat_only_for_ordinary_calls (strict webCompat : Bool) :
    assignmentTargetType strict webCompat (prod .CallExpression [prod .ImportCall []]) = .invalid ∧
    assignmentTargetType strict webCompat (prod .CallExpression [prod .SuperCall []]) = .invalid ∧
    assignmentTargetType strict webCompat (prod .CallExpression [callExpr,prod .TemplateLiteral []]) = .invalid ∧
    assignmentTargetType strict webCompat (prod .CallExpression
      [callExpr,word [46],tokenName (identifier [120])]) = .simple := ⟨rfl,rfl,rfl,rfl⟩

def post (lhs : Node) := prod .UpdateExpression [lhs,word [43,43]]
def pre (lhs : Node) := prod .UpdateExpression [word [45,45],prod .UnaryExpression [prod .UpdateExpression [lhs]]]

theorem updates :
    validExpressionNode false false true (post call) = true ∧
    validExpressionNode true false true (post call) = false ∧
    validExpressionNode false false false (pre call) = false ∧
    validExpressionNode true false true (pre x) = true ∧
    validExpressionNode true false true (post escapedEval) = false ∧
    validExpressionNode true false true (pre (parenthesize (post x))) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def privateKey := privateId (identifier [112])
def privateMember := prod .MemberExpression [prod .MemberExpression [],word [46],privateKey]
def privateChain := prod .OptionalChain [word [63,46],privateKey]
def optional (chain : Node) := prod .OptionalExpression [prod .MemberExpression [],chain]
def deleted (x : Node) := prod .UnaryExpression [word [100,101,108,101,116,101],prod .UnaryExpression [x]]

theorem delete_cases :
    validExpressionNode true false false (deleted (parenthesize (lhsOf privateMember))) = false ∧
    validExpressionNode false false false (deleted (lhsOf privateMember)) = true ∧
    validExpressionNode true false false (deleted (optional privateChain)) = false ∧
    validExpressionNode true false false (deleted (optional (prod .OptionalChain
      [privateChain,word [46],tokenName (identifier [120])]))) = true ∧
    validExpressionNode true false false (deleted (parenthesize (prod .Expression
      [x,word [44],x]))) = true ∧
    assignmentTargetType false true (optional privateChain) = .invalid ∧
    assignmentTargetType true false privateMember = .simple :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem target_positions :
    validExpressionNode false false true (prod .DestructuringAssignmentTarget [call]) = false ∧
    validExpressionNode false false true (prod .AssignmentRestProperty [
      word [46,46,46],prod .DestructuringAssignmentTarget [root Checks.Refinement.patternParse]]) = false ∧
    validExpressionNode false false true (assignment Checks.Refinement.lhs (word [61])) = true ∧
    validExpressions {} true (assignment Checks.Refinement.lhs (word [61])) =
      .error (.invalidTree (some .AssignmentExpression)) ∧
    validExpressions {} true (root Checks.Refinement.emptyCover) =
      .error (.invalidTree (some .PrimaryExpression)) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def proto := identifier [95] [95,112,114,111,116,111,95,95]
def protoPair (id : Node) := prod .PropertyDefinition [prod .PropertyName [
  prod .LiteralPropertyName [tokenName id]],word [58],prod .AssignmentExpression [x]]

def repeated := prod .ObjectLiteral [word [123],prod .PropertyDefinitionList [
  prod .PropertyDefinitionList [protoPair proto],word [44],protoPair (
    identifier [92,117,48,48,53,102] [95,112,114,111,116,111,95,95])],word [125]]

theorem duplicate_proto :
    ExpressionErrors.checkObjectLiteral false repeated = .error .syntaxError ∧
    ExpressionErrors.checkObjectLiteral true repeated = .ok () := ⟨rfl,rfl⟩

end Checks.ExpressionErrors
