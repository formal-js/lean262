module

public import Ecma262.Grammar.ExpressionErrors
public import Ecma262.Runtime.IR
public import Ecma262.Grammar.Literal

@[expose] public section

namespace Ecma262.Runtime.Syntax
open Grammar

/-- An unsupported production is a gap in this library. It is never an
ECMAScript exception or a successful evaluation. -/
inductive Gap where
  | syntaxError
  | unsupported (production : Option NT)
  | stringLimit
  deriving DecidableEq
abbrev Translation (α : Type u) := Except Gap α

/-- A lowered expression. -/
abbrev Expr := IR.Expr

/-- Intermediate results of the expression lowering. -/
inductive Part : Type 1 where
  | literal (p : IR.LiteralPiece)
  | word (text : List Nat)
  | name (s : JSString) (privateId : Bool)
  | oversizedName (units : Units) (large : 2^53 ≤ units.length)
  | expression (x : IR.Expr)
  | arguments (items : List IR.Arg)
  | chain (first : IR.Step) (rest : List IR.Step) (privateRef : Bool)

def result (c : IR.Code) : Part :=
  .expression {code := c}

def property (c : IR.Code) (privateRef : Bool := false) : Part :=
  .expression {code := c, target := .simple, privateRef}

def identifierTarget (strict : Bool) (s : JSString) : Target :=
  if (s == lit "arguments" || s == lit "eval") && strict then .invalid else .simple

/-- Evaluation of an IdentifierReference requires its StringValue.
For a valid name beyond the String bound the requested value does not
exist. Preserve the name for static checks, even under parentheses. -/
def identifierExpr (strict : Bool) (units : Units) : IR.Expr :=
  if fits : units.length < 2^53 then
    let s : JSString := ⟨units,fits⟩
    {code := .identifier s strict,
      target := identifierTarget strict s, identifier := some s, isIdentifierRef := true}
  else
    {code := .oversizedIdentifier, target := .simple, isIdentifierRef := true,
      oversizedIdentifier := some ⟨units,Nat.le_of_not_lt fits⟩}

def identifier (c : Config) (node : Node) : Translation Part := do
  unless validIdentifier c.strict c.moduleGoal node do throw .syntaxError
  let some points := identifierCodePoints node | throw .syntaxError
  return .expression (identifierExpr c.strict (points.flatMap UTF16.encode))

/-- Keep lexical validity separate from the length condition on
StringValue. Static spelling comparisons still have the original units. -/
def publicName (units : Units) : Part :=
  if h : units.length < 2^53 then .name ⟨units,h⟩ false
  else .oversizedName units (Nat.le_of_not_lt h)

/-- The digits of a DecimalLiteral token, as read by NumericValue. -/
def decimalDigits : Node → Option (List Nat)
  | .token .NumericLiteral _ [.production .NumericLiteral _ _ (first :: _)] =>
    if first.symbol == some .DecimalLiteral then some (first.text.filter (· != 95)) else none
  | _ => none

/-- A literal is lowered with its value, except that a DecimalLiteral keeps
its digits: its Number depends on the realm's rounding choice. -/
def literalCode (node : Node) (v : Value) : IR.Code :=
  match decimalDigits node with
  | some ds => .decimal ds
  | none => .literal v

def token (r : Realm) (c : Config) (nt : NT) (node : Node) : Translation Part := do
  match nt with
  | .IdentifierName =>
    let some ps := identifierCodePoints node | throw .syntaxError
    return publicName (ps.flatMap UTF16.encode)
  | .PrivateIdentifier =>
    let some ps := identifierCodePoints node | throw .syntaxError
    let some s := fromUnits (ps.flatMap UTF16.encode) | throw .stringLimit
    return .name s true
  | .NullLiteral | .BooleanLiteral | .NumericLiteral | .StringLiteral =>
    unless validNumeric c.strict node && validString c.strict node do throw .syntaxError
    if let some v := literalValue r.options.roundUp c.strict node then
      return result (literalCode node v)
    -- ParseText also accepts unbounded code-point sequences. In a
    -- literal expression SV is required only by Evaluation. Keep a
    -- missing required String there when the decoded units exceed
    -- the String bound. Malformed lexical trees remain unsupported.
    if let (.StringLiteral,.token .StringLiteral _ [tree@(.production .StringLiteral ..)]) :=
        (nt,node) then
      if let some units := stringUnits tree then
        if 2^53 ≤ units.length then return result .missingString
    throw .stringLimit
  | _ => throw (.unsupported (some nt))

/-- NumericValue of a DecimalLiteral is its decimal Number. -/
theorem decimal_numeric {t : Token} {tree : Node} {ds : List Nat}
    (h : decimalDigits (.token .NumericLiteral t [tree]) = some ds) (choice : NumericText.Choice) :
    numericValue choice tree = (NumericText.decimalNumber choice ds).map Value.number := by
  unfold decimalDigits at h
  split at h
  · rename_i heq
    cases heq
    split at h
    · rename_i dec
      cases h
      simp only [beq_iff_eq] at dec
      simp only [numericValue,dec]
      generalize NumericText.decimalNumber _ _ = o
      cases o <;> rfl
    · cases h
  · cases h

/-- The lowered literal evaluates to the value of the literal. -/
theorem literalCode_eval (r : Realm) {strict : Bool} {node : Node}
    {v : Value} (h : literalValue r.options.roundUp strict node = some v) :
    (literalCode node v).denote r = (do return .value (← (.done v : Program Value))) := by
  unfold literalCode
  split
  · rename_i ds hd
    match node, hd with
    | .token .NumericLiteral t [tree], hd =>
      have num := decimal_numeric hd r.options.roundUp
      simp only [literalValue] at h
      rw [num] at h
      simp only [IR.Code.denote]
      cases dn : NumericText.decimalNumber r.options.roundUp ds with
      | none =>
        cases g : validNumeric strict tree <;> simp [dn,g,guard,failure,Option.map] at h <;>
          cases h
      | some n =>
        cases g : validNumeric strict tree <;> simp [dn,g,guard,failure,Option.map] at h <;>
          cases h <;> rfl
  · rfl

def binaryOp : List Nat → Option BinaryOp
  | [42,42] => some .pow | [42] => some .mul | [47] => some .div | [37] => some .rem
  | [43] => some .add | [45] => some .sub | [60,60] => some .shl | [62,62] => some .shr
  | [62,62,62] => some .ushr | [38] => some .band | [94] => some .bxor | [124] => some .bor
  | _ => none

def comparison : List Nat → Option ComparisonOp
  | [60] => some .lt | [62] => some .gt | [60,61] => some .le | [62,61] => some .ge
  | [105,110] => some .member
  | [105,110,115,116,97,110,99,101,111,102] => some .instanceOf
  | [61,61] => some .equal | [33,61] => some .notEqual
  | [61,61,61] => some .strict | [33,61,61] => some .notStrict
  | _ => none

def logical : List Nat → Option Logical
  | [38,38] => some .and | [124,124] => some .or | [63,63] => some .coalesce
  | _ => none

def unaryOp : List Nat → Option Unary
  | [100,101,108,101,116,101] => some .delete
  | [118,111,105,100] => some .void
  | [116,121,112,101,111,102] => some .typeOf
  | [43] => some .plus | [45] => some .minus | [126] => some .complement
  | [33] => some .negation | _ => none

def assignment (x : IR.Expr) (op : List Nat) (y : IR.Expr) : Translation Part := do
  if x.target == .invalid then throw .syntaxError
  let compat := x.target == .webCompat
  if op == [61] then return result (.assign x.code compat x.assignedName y.code)
  if let some l := logical op.dropLast then
    if compat then throw .syntaxError
    return result (.logicalAssign x.code x.assignedName l y.code)
  let some b := binaryOp op.dropLast | throw (.unsupported (some .AssignmentExpression))
  return result (.compoundAssign x.code compat b y.code)

def infixExpr (nt : NT) (x : IR.Expr) (op : List Nat) (y : IR.Expr) :
    Translation Part := do
  if nt == .AssignmentExpression then return ← assignment x op y
  if op == [44] then return result (.comma x.code y.code)
  if let some b := binaryOp op then return result (.binary x.code b y.code)
  if let some cmp := comparison op then return result (.compare x.code cmp y.code)
  if let some l := logical op then return result (.logical x.code l y.code)
  throw (.unsupported (some nt))

def updateExpr (op : List Nat) (x : IR.Expr) (post : Bool) : Translation Part := do
  if x.target == .invalid then throw .syntaxError
  return result (.update x.code (x.target == .webCompat) (op == [43,43]) post)

def prefixExpr (c : Config) (nt : NT) (op : List Nat) (x : IR.Expr) :
    Translation Part := do
  if op == [43,43] || op == [45,45] then return ← updateExpr op x false
  if op == [110,101,119] then return result (.newBare x.code)
  let some u := unaryOp op | throw (.unsupported (some nt))
  if let .delete := u then
    if c.strict && (x.privateRef || x.identifier.isSome || x.oversizedIdentifier.isSome) then throw .syntaxError
  return result (.unary u x.code)

def argsPart (parts : List Part) : Translation Part := do
  match parts with
  | [.expression x] => return .arguments [.single x.code]
  | [.word [46,46,46],.expression x] => return .arguments [.spread x.code]
  | [.arguments items,.word [44],.expression x] =>
    return .arguments (items ++ [.single x.code])
  | [.arguments items,.word [44],.word [46,46,46],.expression x] =>
    return .arguments (items ++ [.spread x.code])
  | [.word [40],.word [41]] => return .arguments []
  | [.word [40],.arguments items,.word [41]]
  | [.word [40],.arguments items,.word [44],.word [41]] => return .arguments items
  | _ => throw (.unsupported (some .Arguments))

def chainPart (strict tailPosition : Bool) (parts : List Part) :
    Translation Part := do
  let lead :: tail := parts | throw (.unsupported (some .OptionalChain))
  let step ← match tail with
    | [.arguments items] => pure (IR.Step.call items tailPosition)
    | [.word [91],.expression x,.word [93]] => pure (.computed x.code strict)
    | [.name s false] | [.word [46],.name s false] => pure (.named s strict)
    | [.oversizedName ..] | [.word [46],.oversizedName ..] => pure (.unavailableName strict)
    | [.name s true] | [.word [46],.name s true] => pure (.privateName s)
    | _ => throw (.unsupported (some .OptionalChain))
  let priv := match step with | .privateName _ => true | _ => false
  match lead with
  | .word [63,46] => return .chain step [] priv
  | .chain first more _ => return .chain first (more ++ [step]) priv
  | _ => throw (.unsupported (some .OptionalChain))

def callExpr (r : Realm) (c : Config) (legacyCalls tailPosition : Bool) (x : IR.Expr)
    (items : List IR.Arg) : Translation Part := do
  let target := if (r.browser || legacyCalls) && !c.strict then Target.webCompat else .invalid
  return .expression {code := .call x.code items c.strict tailPosition, target}

def expressionProduction : NT → Bool
  | .Literal | .PrimaryExpression | .CoverParenthesizedExpressionAndArrowParameterList
  | .ParenthesizedExpression | .MemberExpression | .SuperProperty | .MetaProperty
  | .ImportMeta | .ImportCall | .NewTarget | .NewExpression | .CallExpression | .SuperCall | .Arguments
  | .ArgumentList | .OptionalExpression | .OptionalChain | .LeftHandSideExpression
  | .CallMemberExpression | .CoverCallExpressionAndAsyncArrowHead | .UpdateExpression
  | .UnaryExpression | .ExponentiationExpression | .MultiplicativeExpression
  | .MultiplicativeOperator | .AdditiveExpression | .ShiftExpression | .RelationalExpression
  | .EqualityExpression | .BitwiseANDExpression | .BitwiseORExpression | .BitwiseXORExpression
  | .LogicalANDExpression | .LogicalORExpression | .CoalesceExpression | .CoalesceExpressionHead
  | .ShortCircuitExpression | .ConditionalExpression | .AssignmentExpression
  | .AssignmentOperator | .Expression => true
  | _ => false

/-- How `production` lowers a nonterminal. The lowering dispatches on this
small type: `ExprKind.of nt` is a closed term for each node, which the
kernel evaluates once per nonterminal, while a match on `NT` itself
instantiates a case split over all its constructors at every node. -/
inductive ExprKind where
  | none | args | chain | newTarget | importMeta | importCall | general

def ExprKind.of : NT → ExprKind
  | .Arguments | .ArgumentList => .args
  | .OptionalChain => .chain
  | .NewTarget => .newTarget
  | .ImportMeta => .importMeta
  | .ImportCall => .importCall
  | .Literal | .PrimaryExpression | .CoverParenthesizedExpressionAndArrowParameterList
  | .ParenthesizedExpression | .MemberExpression | .SuperProperty | .MetaProperty
  | .NewExpression | .CallExpression | .SuperCall
  | .OptionalExpression | .LeftHandSideExpression
  | .CallMemberExpression | .CoverCallExpressionAndAsyncArrowHead | .UpdateExpression
  | .UnaryExpression | .ExponentiationExpression | .MultiplicativeExpression
  | .MultiplicativeOperator | .AdditiveExpression | .ShiftExpression | .RelationalExpression
  | .EqualityExpression | .BitwiseANDExpression | .BitwiseORExpression | .BitwiseXORExpression
  | .LogicalANDExpression | .LogicalORExpression | .CoalesceExpression | .CoalesceExpressionHead
  | .ShortCircuitExpression | .ConditionalExpression | .AssignmentExpression
  | .AssignmentOperator | .Expression => .general
  | _ => .none

theorem ExprKind.of_ne_none {nt : NT} : ExprKind.of nt ≠ .none ↔ expressionProduction nt = true := by
  cases nt <;> simp [ExprKind.of,expressionProduction]

/-- A general expression production with one part. -/
def production1 (p : Part) : Translation Part :=
  match p with
  | .word [116,104,105,115] => return result .this
  | x => return x

/-- A general expression production with two parts. -/
def production2 (r : Realm) (c : Config) (legacyCalls : Bool) (nt : NT) (tailPosition : Bool)
    (a b : Part) : Translation Part :=
  match a,b with
  | .word [115,117,112,101,114],.arguments items => return result (.superCall items)
  | .expression x,.arguments items => callExpr r c legacyCalls tailPosition x items
  | .expression x,.chain first rest priv =>
    return .expression {code := .optionalChain x.code first rest, privateRef := priv}
  | .word op,.expression x => prefixExpr c nt op x
  | .expression x,.word op =>
    if op == [43,43] || op == [45,45] then updateExpr op x true
    else throw (.unsupported (some nt))
  | _,_ => throw (.unsupported (some nt))

/-- A general expression production with three parts. -/
def production3 (c : Config) (nt : NT) (a b d : Part) : Translation Part :=
  match a,b,d with
  | .expression x,.word op,.expression y => infixExpr nt x op y
  | .name name true,.word [105,110],.expression y => return result (.privateIn name y.code)
  | .word [40],.expression x,.word [41] => return .expression {x with isIdentifierRef := false}
  | .expression x,.word [46],.name s false => return property (.identifierKey x.code s c.strict)
  | .expression x,.word [46],.oversizedName .. => return property (.unavailableKey x.code c.strict)
  | .expression x,.word [46],.name s true => return property (.privateKey x.code s) true
  | .word [115,117,112,101,114],.word [46],.name s false =>
    return property (.superIdentifierKey s c.strict)
  | .word [115,117,112,101,114],.word [46],.oversizedName .. =>
    return property (.superUnavailableKey c.strict)
  | .word [110,101,119],.expression x,.arguments items => return result (.new x.code items)
  | _,_,_ => throw (.unsupported (some nt))

/-- A general expression production with four parts. -/
def production4 (c : Config) (nt : NT) (a b d e : Part) : Translation Part :=
  match a,b,d,e with
  | .expression x,.word [91],.expression keyExpr,.word [93] =>
    return property (.expressionKey x.code keyExpr.code c.strict)
  | .word [115,117,112,101,114],.word [91],.expression keyExpr,.word [93] =>
    return property (.superExpressionKey keyExpr.code c.strict)
  | _,_,_,_ => throw (.unsupported (some nt))

/-- A general expression production with five parts. -/
def production5 (nt : NT) (a b d e f : Part) : Translation Part :=
  match a,b,d,e,f with
  | .expression x,.word [63],.expression y,.word [58],.expression z =>
    return result (.conditional x.code y.code z.code)
  | _,_,_,_,_ => throw (.unsupported (some nt))

/-- The productions without a dedicated lowering, by their parts. Each
number of parts has its own small match. -/
def generalProduction (r : Realm) (c : Config) (legacyCalls : Bool) (nt : NT) (parts : List Part)
    (tailPosition : Bool) : Translation Part :=
  match parts with
  | [a] => production1 a
  | [a,b] => production2 r c legacyCalls nt tailPosition a b
  | [a,b,d] => production3 c nt a b d
  | [a,b,d,e] => production4 c nt a b d e
  | [a,b,d,e,f] => production5 nt a b d e f
  | _ => throw (.unsupported (some nt))

def importCallProduction (nt : NT) (parts : List Part) : Translation Part :=
  match parts with
  | [_,_,.expression x,_] | [_,_,.expression x,_,_] =>
    return result (.importCall x.code)
  | [_,_,.expression x,_,.expression opts,_] | [_,_,.expression x,_,.expression opts,_,_] =>
    return result (.importCallWith x.code opts.code)
  | _ => throw (.unsupported (some nt))

/-- The standalone entry point defaults to a non-tail position. Strict
mode and the module goal are supplied by the enclosing syntactic context. -/
def production (r : Realm) (c : Config) (legacyCalls : Bool) (nt : NT) (parts : List Part)
    (tailPosition : Bool := false) : Translation Part :=
  match ExprKind.of nt with
  | .none => throw (.unsupported (some nt))
  | .args => argsPart parts
  | .chain => chainPart c.strict tailPosition parts
  | .newTarget => return result .newTarget
  | .importMeta => do
    unless c.moduleGoal do throw .syntaxError
    return result .importMeta
  | .importCall => importCallProduction nt parts
  | .general => generalProduction r c legacyCalls nt parts tailPosition

theorem production_general {r : Realm} {c : Config} {legacyCalls : Bool} {nt : NT}
    {parts : List Part} {tailPosition : Bool} (h : ExprKind.of nt = .general) :
    production r c legacyCalls nt parts tailPosition =
      generalProduction r c legacyCalls nt parts tailPosition := by
  rw [production,h]

theorem production_infix {r : Realm} {c : Config} {legacyCalls : Bool} {nt : NT}
    {tailPosition : Bool} {x y : IR.Expr} {op : List Nat} (h : ExprKind.of nt = .general) :
    production r c legacyCalls nt [.expression x,.word op,.expression y] tailPosition =
      infixExpr nt x op y := by
  rw [production_general h]; rfl

def pendingCover (node : Node) : Option NT :=
  (normalizeEquivalentCovers node).fold fun current children =>
    (Supplemental.request current).map (·.goal) <|> children.findSome? id

def translate (r : Realm) (c : Config) (legacyCalls : Bool) (node : Node) :
    Translation Part :=
  if !runtimeCoversReady node then .error (.unsupported (pendingCover node)) else
  node.fold fun current below => do
    unless validExpressionNode c.strict c.moduleGoal (r.browser || legacyCalls) current do throw .syntaxError
    match current with
    | .terminal _ => return .word current.text
    | .token nt .. => token r c nt current
    | .production .IdentifierReference .. => identifier c current
    | .production nt .. => production r c legacyCalls nt (← below.mapM id)

/-- The data lowering of an expression node. -/
def expressionNode (r : Realm) (c : Config) (legacyCalls : Bool) (node : Node) :
    Translation IR.Expr := do
  let .expression x ← translate r c legacyCalls node | throw (.unsupported node.symbol)
  return x

/-- The data lowering of a standalone expression. -/
def expressionData (r : Realm) (legacyCalls : Bool)
    (d : Parse c .Expression args tokens) : Translation IR.Expr := do
  let config := {c with strict := c.strict || c.moduleGoal}
  let .expression x ← translate r config legacyCalls (root d) | throw (.unsupported (some .Expression))
  return x

/-- The evaluation of a standalone expression is the denotation of its
data lowering. -/
def expression (r : Realm) (legacyCalls : Bool)
    (d : Parse c .Expression args tokens) : Translation Evaluation :=
  (expressionData r legacyCalls d).map (·.eval r)

/-- Source-level relation for expressions whose lexical contexts are
given. Only successfully translated parses yield an evaluation rule. -/
inductive Evaluates (r : Realm) (c : Config) (legacyCalls : Bool)
    (contexts : List (Bool × Bool)) (source : Source) (args : List Argument)
    (δ : Dispatch) (h : Heap) (h' : Heap) (out : Outcome Operand) : Prop where
  | parsed (lexed : tokenizes c contexts source tokens)
      (tree : Parse c .Expression args tokens) (translated : expression r legacyCalls tree = .ok p)
      (executed : Runs δ h p h' out) :
      Evaluates r c legacyCalls contexts source args δ h h' out

end Ecma262.Runtime.Syntax
