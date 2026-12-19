module

public import Ecma262.Runtime.Reference
public import Ecma262.Operators

@[expose] public section

namespace Ecma262.Runtime

inductive ArgumentItem where
  | single (expr : Evaluation)
  | spread (expr : Evaluation)

def argumentListEvaluation (r : Realm) (items : List ArgumentItem) : Arguments := do
  let mut args := []
  for item in items do
    match item with
    | .single expr => args := args ++ [← evalValue r expr]
    | .spread expr =>
      let it ← getSyncIterator r (← evalValue r expr)
      args := args ++ (← it.toList r)
  return args

inductive ChainStep where
  | call (args : Arguments) (tailPosition : Bool)
  | computed (expr : Evaluation) (strict : Bool)
  | named (name : JSString) (strict : Bool)
  | unavailableName (strict : Bool)
  | privateName (name : JSString)

/-- EvaluatePropertyAccessWithIdentifierKey first needs the StringValue
of the name. A valid identifier need not fit in an ECMAScript String.
This demand is made only after obtaining the base value. -/
def unavailableProperty (base : Value) (strict : Bool) : Program Reference := do
  return evaluatePropertyAccessWithIdentifierKey base (← required none) strict

def chainEvaluation (r : Realm) (base : Value) (source : Operand) : ChainStep → Evaluation
  | .call args tailPosition => do return .value (← evaluateCall base source args tailPosition)
  | .computed expr strict => do
    return .ref (← evaluatePropertyAccessWithExpressionKey r base expr strict)
  | .named name strict => return .ref (evaluatePropertyAccessWithIdentifierKey base name strict)
  | .unavailableName strict => do return .ref (← unavailableProperty base strict)
  | .privateName name => do return .ref (← makePrivateReference base name)

def extendChain (r : Realm) (base : Evaluation) (step : ChainStep) : Evaluation := do
  let (v,ref) ← readOperand r (← base)
  chainEvaluation r v ref step

def optionalChain (r : Realm) (base : Evaluation) (first : ChainStep)
    (rest : List ChainStep) : Evaluation := do
  let (v,ref) ← readOperand r (← base)
  if v = .undefined ∨ v = .null then return .value .undefined
  rest.foldl (extendChain r) (chainEvaluation r v ref first)

def binaryResult (r : Realm) (a : Value) (op : BinaryOp) (b : Value) : Program Value := do
  match ← interpret (applyStringOrNumericBinaryOperator r.options a op b) with
  | .value v => return v
  | .power x y => return .number (r.power x y)
  | .concat x y => return .string (← buildString (x.val ++ y.val))

def binaryExpression (r : Realm) (lhs : Evaluation) (op : BinaryOp) (rhs : Evaluation) :
    Program Value := do
  let x ← evalValue r lhs
  let y ← evalValue r rhs
  binaryResult r x op y

inductive ComparisonOp where
  | lt | le | gt | ge | instanceOf | member | equal | notEqual | strict | notStrict

def compareExpression (r : Realm) (lhs : Evaluation) (op : ComparisonOp) (rhs : Evaluation) :
    Program Bool := do
  let x ← evalValue r lhs
  let y ← evalValue r rhs
  match op with
  | .lt => return (← interpret (isLessThan r.options x y true)) == some true
  | .gt => return (← interpret (isLessThan r.options y x false)) == some true
  | .le => return (← interpret (isLessThan r.options y x false)) == some false
  | .ge => return (← interpret (isLessThan r.options x y true)) == some false
  | .instanceOf => instanceOfOperator r x y
  | .member =>
    let o ← requireObject y
    hasProperty o (← propertyKey r x)
  | .equal => interpret (isLooselyEqual r.options y x)
  | .notEqual => return !(← interpret (isLooselyEqual r.options y x))
  | .strict => return y.isStrictlyEqual x
  | .notStrict => return !y.isStrictlyEqual x

def privateIn (r : Realm) (identifier : JSString) (rhs : Evaluation) : Program Bool := do
  let obj ← requireObject (← evalValue r rhs)
  let env ← required (← currentContext).privateEnv
  let name ← required (env.resolve identifier)
  return (privateElementFind (← read obj) name).isSome

inductive Logical where | and | or | coalesce

def Logical.needsRight (r : Realm) (v : Value) : Logical → Bool
  | .and => v.toBoolean r.options.web
  | .or => !v.toBoolean r.options.web
  | .coalesce => v == .undefined || v == .null

def logicalExpression (r : Realm) (lhs : Evaluation) (op : Logical) (rhs : Evaluation) :
    Program Value := do
  let x ← evalValue r lhs
  if op.needsRight r x then evalValue r rhs else return x

def conditional (r : Realm) (test yes no : Evaluation) : Program Value := do
  let v ← evalValue r test
  evalValue r (if v.toBoolean r.options.web then yes else no)

def comma (r : Realm) (lhs rhs : Evaluation) : Program Value := do
  let _ ← evalValue r lhs
  evalValue r rhs

inductive AssignmentRhs where
  | expression (eval : Evaluation)
  | anonymous (eval : Evaluation) (named : JSString → Program Value)

def AssignmentRhs.evaluate (r : Realm) (identifier : Option JSString) :
    AssignmentRhs → Program Value
  | .expression eval => evalValue r eval
  | .anonymous eval named => match identifier with
    | some name => named name
    | none => evalValue r eval

def assign (r : Realm) (lhs : Evaluation) (webCompat : Bool)
    (identifier : Option JSString) (rhs : AssignmentRhs) : Program Value := do
  let ref ← lhs
  if webCompat then return ← .raise .referenceError
  let value ← rhs.evaluate r identifier
  putValue r ref value
  return value

def compoundAssign (r : Realm) (lhs : Evaluation) (webCompat : Bool) (op : BinaryOp)
    (rhs : Evaluation) : Program Value := do
  let operand ← lhs
  if webCompat then return ← .raise .referenceError
  let (x,ref) ← readOperand r operand
  let result ← binaryResult r x op (← evalValue r rhs)
  putValue r ref result
  return result

def logicalAssign (r : Realm) (lhs : Evaluation) (identifier : Option JSString)
    (op : Logical) (rhs : AssignmentRhs) : Program Value := do
  let (x,ref) ← readOperand r (← lhs)
  unless op.needsRight r x do return x
  let result ← rhs.evaluate r identifier
  putValue r ref result
  return result

theorem optional_skips_null (r : Realm) (step : ChainStep) (rest : List ChainStep) :
    optionalChain r (.done (.value .null)) step rest = .done (.value .undefined) := rfl

theorem and_skips_false (r : Realm) (rhs : Evaluation) :
    logicalExpression r (.done (.value (.boolean false))) .and rhs =
      .done (.boolean false) := rfl

theorem coalesce_retains_false (r : Realm) (rhs : Evaluation) :
    logicalExpression r (.done (.value (.boolean false))) .coalesce rhs =
      .done (.boolean false) := rfl

end Ecma262.Runtime
