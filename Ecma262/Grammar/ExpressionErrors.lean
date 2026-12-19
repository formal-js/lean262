module

public import Ecma262.Grammar.Classes
public import Ecma262.Grammar.Template
public import Ecma262.Grammar.RegExpLiteral

@[expose] public section

namespace Ecma262.Grammar

/-- Static Semantics: AssignmentTargetType. The optional third outcome
records a runtime ReferenceError following evaluation of the call. -/
inductive AssignmentTargetType where
  | simple
  | webCompat
  | invalid
  deriving DecidableEq

namespace ExpressionErrors

/-- The three questions differ on parentheses. Parentheses propagate
AssignmentTargetType and delete restrictions, but stop IsIdentifierRef. -/
structure Shape where
  target : AssignmentTargetType := .invalid
  identifierRef : Bool := false
  restrictedDelete : Bool := false

def identifierTarget (strict : Bool) (tree : Node) : AssignmentTargetType := Id.run do
  if let [.terminal _] := tree.children then return .simple
  let some points := identifierCodePoints tree | return if strict then .invalid else .simple
  let name := points.map Fin.val
  if name == [101,118,97,108] || name == [97,114,103,117,109,101,110,116,115] then
    return if strict then .invalid else .simple
  return .simple

/-- Outside strict mode every identifier is a simple assignment target. -/
theorem identifierTarget_sloppy (tree : Node) : identifierTarget false tree = .simple := by
  unfold identifierTarget
  simp only [Id.run]
  split
  · rfl
  · split <;> (try split) <;> first | rfl | contradiction

def callTarget (strict webCompat : Bool) : AssignmentTargetType :=
  if webCompat && !strict then .webCompat else .invalid

def chain : NT → Bool
  | .NewExpression | .LeftHandSideExpression | .UpdateExpression | .UnaryExpression
  | .ExponentiationExpression | .MultiplicativeExpression | .AdditiveExpression
  | .ShiftExpression | .RelationalExpression | .EqualityExpression | .BitwiseANDExpression
  | .BitwiseXORExpression | .BitwiseORExpression | .LogicalANDExpression
  | .LogicalORExpression | .ShortCircuitExpression | .ConditionalExpression
  | .AssignmentExpression | .Expression | .DestructuringAssignmentTarget => true
  | _ => false

def shape (strict webCompat : Bool) (tree : Node) : Shape :=
  tree.fold fun node below =>
    match node, below with
    | .production .IdentifierReference .., _ =>
      {target := identifierTarget strict node, identifierRef := true, restrictedDelete := true}
    | .production .PrimaryExpression _ _ [.production .IdentifierReference ..], [x]
    | .production .PrimaryExpression _ _ [.production .ParenthesizedExpression ..], [x]
    | .production .PrimaryExpression _ _ [.production .CoverParenthesizedExpressionAndArrowParameterList ..], [x]
    | .production .MemberExpression _ _ [.production .PrimaryExpression ..], [x] => x
    | .production .ParenthesizedExpression _ _ [_,.production .Expression ..,_], [_,x,_]
    | .production .CoverParenthesizedExpressionAndArrowParameterList _ _
        [_,.production .Expression ..,_], [_,x,_] => {x with identifierRef := false}
    | .production .MemberExpression _ _ [.production .SuperProperty ..], _
    | .production .MemberExpression _ _ [_,_,.production .Expression ..,_], _
    | .production .CallExpression _ _ [_,_,.production .Expression ..,_], _
    | .production .MemberExpression _ _ [_,_,.token .IdentifierName ..], _
    | .production .CallExpression _ _ [_,_,.token .IdentifierName ..], _ => {target := .simple}
    | .production .MemberExpression _ _ [_,_,.token .PrivateIdentifier ..], _
    | .production .CallExpression _ _ [_,_,.token .PrivateIdentifier ..], _ =>
      {target := .simple, restrictedDelete := true}
    | .production .CallExpression _ _ [.production .CoverCallExpressionAndAsyncArrowHead ..], _
    | .production .CallExpression _ _ [.production .CallMemberExpression ..], _
    | .production .CallExpression _ _ [_,.production .Arguments ..], _ =>
      {target := callTarget strict webCompat}
    | .production .OptionalChain _ _ [_,.token .PrivateIdentifier ..], _
    | .production .OptionalChain _ _ [_,_,.token .PrivateIdentifier ..], _ =>
      {restrictedDelete := true}
    | .production .OptionalExpression .., [_,last] =>
      {restrictedDelete := last.restrictedDelete}
    | .production nt .., [x] => if chain nt then x else {}
    | _, _ => {}

end ExpressionErrors

def assignmentTargetType (strict webCompat : Bool) (tree : Node) : AssignmentTargetType :=
  (ExpressionErrors.shape strict webCompat tree).target

def isIdentifierRef (tree : Node) : Bool :=
  (ExpressionErrors.shape false false tree).identifierRef

/-- The pinned delete rule applies IsStrict to the derived phrase.
A larger expression such as a comma expression breaks the derivation. -/
def validDeleteOperand (strict : Bool) (operand : Node) : Bool :=
  !(ExpressionErrors.shape strict false operand).restrictedDelete || !strict

def validLeftHandSide (moduleGoal : Bool) (node : Node) : Bool :=
  match node with
  | .production .ImportMeta .. => moduleGoal
  | .production .OptionalChain _ _ [_,.production .TemplateLiteral ..] => false
  | _ => true

namespace ExpressionErrors

def validAssignment (strict webCompat : Bool) (lhs op : Node) : Bool :=
  let plain := Supplemental.terminal op [61]
  if lhs.symbol == some .AssignmentPattern then plain
  else if plain && isDestructuring lhs then true
  else
    let target := assignmentTargetType strict webCompat lhs
    if plain || op.symbol == some .AssignmentOperator then target != .invalid
    else target == .simple

def pattern (lhs : Node) : Bool :=
  lhs.symbol == some .AssignmentPattern || isDestructuring lhs

end ExpressionErrors

/-- Local early errors. Check the production before translating its
children, including in the two prohibited tagged optional chains.
A raw destructuring cover still requires the separate supplemental parse. -/
def validExpressionNode (strict moduleGoal webCompat : Bool) (node : Node) : Bool :=
  match node with
  | .production .UpdateExpression _ _ [.terminal _,x]
  | .production .UpdateExpression _ _ [x,.terminal _] =>
    assignmentTargetType strict webCompat x != .invalid
  | .production .UnaryExpression _ _ [op,x] =>
    !Supplemental.terminal op [100,101,108,101,116,101] || validDeleteOperand strict x
  | .production .AssignmentExpression _ _ [lhs,op,_] =>
    ExpressionErrors.validAssignment strict webCompat lhs op
  | .production .AssignmentProperty _ _ (x@(.production .IdentifierReference ..) :: _) =>
    assignmentTargetType strict webCompat x == .simple
  | .production .DestructuringAssignmentTarget _ _ [x] =>
    ExpressionErrors.pattern x || assignmentTargetType strict webCompat x == .simple
  | .production .AssignmentRestProperty _ _ [_,.production .DestructuringAssignmentTarget _ _ [x]] =>
    !ExpressionErrors.pattern x
  | .production .ForInOfStatement _ _ children =>
    children.all fun child =>
      child.symbol != some .LeftHandSideExpression || isDestructuring child ||
      assignmentTargetType strict webCompat child != .invalid
  | _ => validLeftHandSide moduleGoal node

/-- The nonterminals whose productions `validExpressionNode` can reject. -/
def exprChecked : NT → Bool
  | .UpdateExpression | .UnaryExpression | .AssignmentExpression | .AssignmentProperty
  | .DestructuringAssignmentTarget | .AssignmentRestProperty | .ForInOfStatement | .ImportMeta
  | .OptionalChain => true
  | _ => false

/-- Whether `validExpressionNode` needs to inspect a node. It depends only
on the node's nonterminal, so it evaluates once per nonterminal. -/
def exprGuard : Node → Bool
  | .production nt .. => exprChecked nt
  | _ => false

@[simp] theorem exprGuard_production {nt : NT} {ts : Stream} {ρ : Env} {ns : List Node} :
    exprGuard (.production nt ts ρ ns) = exprChecked nt := rfl

theorem validExpressionNode_unguarded {strict moduleGoal webCompat : Bool} {node : Node}
    (h : exprGuard node = false) : validExpressionNode strict moduleGoal webCompat node = true := by
  unfold validExpressionNode
  split <;> simp_all [exprGuard,exprChecked]
  unfold validLeftHandSide
  split <;> simp_all

theorem exprGuard_of_invalid {strict moduleGoal webCompat : Bool} {node : Node}
    (h : validExpressionNode strict moduleGoal webCompat node = false) : exprGuard node = true := by
  cases g : exprGuard node
  · rw [validExpressionNode_unguarded g] at h; cases h
  · rfl

namespace ExpressionErrors

/-- Only colon definitions with literal property names participate.
Computed keys and methods do not contribute, even with this spelling. -/
def protoDefinition (node : Node) : ModuleResult Bool := do
  let .production .PropertyDefinition _ _
      [.production .PropertyName _ _ [.production .LiteralPropertyName _ _ [key]],_,_] := node
    | return false
  let proto : Units := [95,95,112,114,111,116,111,95,95]
  match key with
  | .token .IdentifierName .. =>
    let some name := identifierCodePoints key | throw .syntaxError
    return name.flatMap UTF16.encode == proto
  | .token .StringLiteral .. =>
    -- Comparing SV with a fixed name only needs its decoded units. Even
    -- when no String can hold those units, equality with this name is false.
    let some name := stringUnits key | throw .stringLimit
    return name == proto
  | .token .NumericLiteral .. => return false
  | _ => ModuleNames.invalid key

def checkObjectLiteral (parseJSON : Bool) (node : Node) : ModuleResult Unit := do
  if parseJSON then return ()
  let definitions := node.fold (α := List Node) fun n below =>
    match n.symbol with
    | some .ObjectLiteral | some .PropertyDefinitionList => below.flatten
    | some .PropertyDefinition => [n]
    | _ => []
  let mut seen := false
  for definition in definitions do
    if ← protoDefinition definition then
      if seen then throw .syntaxError
      seen := true

/-- On a refined parse, generalized object literals that have become
assignment patterns no longer trigger initializer-specific errors. -/
def checkPrimary (strict moduleGoal parseJSON : Bool) (node : Node) : ModuleResult Unit := do
  match node with
  | .production .IdentifierReference .. | .production .BindingIdentifier ..
  | .production .LabelIdentifier .. =>
    -- The Identifier early errors compare StringValue with reserved
    -- words even for an unused local name. A function expression's
    -- private binding need not occur in any enclosing BoundNames list.
    -- Label sets also require a String, including for an unused label.
    unless validIdentifier strict moduleGoal node do throw .syntaxError
    unless (identifierStringValue node).isSome do throw .stringLimit
  | .token .IdentifierName .. =>
    unless (identifierCodePoints node).isSome do throw .syntaxError
  | .token .PrivateIdentifier .. =>
    -- Every private declaration or use requires StringValue at the
    -- static checking stage. Distinguish an invalid escape from a
    -- well-spelled name for which that value cannot exist.
    let some ps := identifierCodePoints node | throw .syntaxError
    unless (fromUnits (ps.flatMap UTF16.encode)).isSome do throw .stringLimit
  | .token .StringLiteral .. =>
    unless validString strict node do throw .syntaxError
  | .token .NumericLiteral .. =>
    unless validNumeric strict node do throw .syntaxError
  | .production .TemplateLiteral .. =>
    unless validTemplate node do throw .syntaxError
  | .production .ObjectLiteral .. => checkObjectLiteral parseJSON node
  | .production .PropertyDefinition _ _ [.production .CoverInitializedName ..] =>
    throw .syntaxError
  | .production .PropertyDefinition _ _ [method@(.production .MethodDefinition ..)] =>
    if classHasDirectSuper method || !(privateBoundIdentifiers method).isEmpty then
      throw .syntaxError
  | _ => pure ()

def check (cfg : Config) (webCompat parseJSON : Bool) (tree : Node) : ModuleResult Unit := do
  let tree := normalizeEquivalentCovers tree
  unless fullyRefined tree do return ← ModuleNames.invalid tree
  let strict := cfg.strict || cfg.moduleGoal || hasUseStrictDirective tree
  forEachWithMode strict tree fun mode node => do
    unless validExpressionNode mode cfg.moduleGoal webCompat node do throw .syntaxError
    checkPrimary mode cfg.moduleGoal parseJSON node

end ExpressionErrors

/-- Executable expression checks for a complete syntactic unit. Keep missing
supplemental evidence separate from a proved early Syntax Error. Regular
expression grammar acceptance has its own derivation relation below. -/
def validExpressions (cfg : Config) (webCompat : Bool) (tree : Node) : ModuleResult Unit :=
  ExpressionErrors.check cfg webCompat false tree

/-- RegExp literal validity additionally requires the pattern grammar
under the mode selected by the literal's flags. -/
def ValidExpressions (cfg : Config) (webCompat parseJSON : Bool) (tree : Node) : Prop :=
  ExpressionErrors.check cfg webCompat parseJSON tree = .ok () ∧
  tree.fold (α := Prop) fun node below =>
    match node with
    | .token .RegularExpressionLiteral .. => RegExp.isValidRegularExpressionLiteral cfg.annexB node
    | _ => ∀ p ∈ below, p

end Ecma262.Grammar
