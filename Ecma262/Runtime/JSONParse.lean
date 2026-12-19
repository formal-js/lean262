module

public import Ecma262.Runtime.JSONStringify
public import Ecma262.Grammar.Literal

@[expose] public section

namespace Ecma262.Runtime.JSON

/- The JSON subset of Script has exactly these semantic nodes. A primitive
keeps the complete original token spelling (including the unary minus).
Object members remain in source order, with duplicate names intact. -/
inductive Tree where
  | atom (source : JSString) (value : Value)
  | array (items : List Tree)
  | object (properties : List (JSString × Tree))

namespace Parser

def decodeStringTail : Units → Option Units
  | [] => none
  | u :: xs => do
    if u.val == 34 then
      guard xs.isEmpty
      return []
    if u.val == 92 then
      let v :: tail := xs | none
      if v.val == 117 then
        let a :: b :: c :: d :: more := tail | none
        let n ← NumericText.readDigits ⟨16,by decide⟩ [a.val,b.val,c.val,d.val]
        if h : n < 65536 then return ⟨n,h⟩ :: (← decodeStringTail more)
        else none
      else
        guard ([34,92,47,98,102,110,114,116].contains v.val)
        let n := Grammar.characterEscape v.val
        if h : n < 65536 then return ⟨n,h⟩ :: (← decodeStringTail tail)
        else none
    guard (32 ≤ u.val)
    return u :: (← decodeStringTail xs)

inductive Token where
  | literal (source : JSString) (value : Value)
  | leftSquare | rightSquare | leftBrace | rightBrace | colon | comma

def bareToken (choice : NumericText.Choice) (units : Units) : Option Token := do
  let spelling ← Grammar.fromUnits units
  if spelling == lit "null" then return .literal spelling .null
  if spelling == lit "true" then return .literal spelling (.boolean true)
  if spelling == lit "false" then return .literal spelling (.boolean false)
  let ns := units.map Fin.val
  guard (numberToken ns)
  return .literal spelling (.number (← NumericText.decimalNumber choice ns))

def punctuation : Nat → Option Token
  | 91 => some .leftSquare
  | 93 => some .rightSquare
  | 123 => some .leftBrace
  | 125 => some .rightBrace
  | 58 => some .colon
  | 44 => some .comma
  | _ => none

inductive LexState where
  | outside (pending : Units)
  | inside (body : Units) (escaped : Bool)

abbrev Lexing := LexState × List Token

def flush (choice : NumericText.Choice) (pending : Units) (out : List Token) :
    Option (List Token) := do
  if pending.isEmpty then return out
  return (← bareToken choice pending.reverse) :: out

def readUnit (choice : NumericText.Choice) (lex : Lexing) (u : Unit16) : Option Lexing := do
  let (state,out) := lex
  match state with
  | .outside pending =>
    if u.val == 34 then return (.inside [] false,← flush choice pending out)
    if [9,10,13,32].contains u.val then return (.outside [],← flush choice pending out)
    if let some tok := punctuation u.val then
      return (.outside [],tok :: (← flush choice pending out))
    return (.outside (u :: pending),out)
  | .inside rev escaped =>
    if !escaped && u.val == 34 then
      let body := (u :: rev).reverse
      let source ← Grammar.fromUnits (34 :: body)
      let s ← Grammar.fromUnits (← decodeStringTail body)
      return (.outside [],.literal source (.string s) :: out)
    return (.inside (u :: rev) (!escaped && u.val == 92),out)

def tokenize (choice : NumericText.Choice) (s : JSString) : Option (List Token) := do
  let (.outside pending,out) ← s.val.foldlM (readUnit choice) (.outside [],[]) | none
  return (← flush choice pending out).reverse

inductive ArrayPhase where
  | start | needValue | afterValue

inductive ObjectPhase where
  | start | needKey | needColon (k : JSString) | needValue (k : JSString) | afterValue

inductive Context where
  | root
  | complete (t : Tree)
  | array (rev : List Tree) (phase : ArrayPhase)
  | object (rev : List (JSString × Tree)) (phase : ObjectPhase)

def Context.acceptsValue : Context → Bool
  | .root | .array _ .start | .array _ .needValue | .object _ (.needValue _) => true
  | _ => false

def Context.accept (ctx : Context) (t : Tree) : Option Context :=
  match ctx with
  | .root => some (.complete t)
  | .array rev .start | .array rev .needValue => some (.array (t :: rev) .afterValue)
  | .object rev (.needValue k) => some (.object ((k,t) :: rev) .afterValue)
  | _ => none

abbrev Stack := Context × List Context

def closeContainer (outer : List Context) (t : Tree) : Option Stack := do
  let ctx :: more := outer | none
  return (← ctx.accept t,more)

/-- Each transition consumes exactly one token. The two distinct states
before the first item and after a comma exclude trailing commas. -/
def consume (stack : Stack) (token : Token) : Option Stack := do
  let (ctx,outer) := stack
  match token,ctx with
  | .leftSquare,_ =>
    guard ctx.acceptsValue
    return (.array [] .start,ctx :: outer)
  | .leftBrace,_ =>
    guard ctx.acceptsValue
    return (.object [] .start,ctx :: outer)
  | .rightSquare,.array rev .start | .rightSquare,.array rev .afterValue =>
    closeContainer outer (.array rev.reverse)
  | .rightBrace,.object rev .start | .rightBrace,.object rev .afterValue =>
    closeContainer outer (.object rev.reverse)
  | .comma,.array rev .afterValue => return (.array rev .needValue,outer)
  | .comma,.object rev .afterValue => return (.object rev .needKey,outer)
  | .literal _ (.string k),.object rev .start | .literal _ (.string k),.object rev .needKey =>
    return (.object rev (.needColon k),outer)
  | .colon,.object rev (.needColon k) => return (.object rev (.needValue k),outer)
  | .literal source val,_ => return (← ctx.accept (.atom source val),outer)
  | _,_ => none

def document (choice : NumericText.Choice) (s : JSString) : Option Tree := do
  let tokens ← tokenize choice s
  let (.complete tree,[]) ← tokens.foldlM consume (.root,[]) | none
  return tree

end Parser

mutual
def Tree.fold {α : Type u} (leaf : Tree → JSString → Value → α)
    (arr : Tree → List α → α) (obj : Tree → List (JSString × α) → α) (t : Tree) : α :=
  match t with
  | .atom src v => leaf t src v
  | .array ts => arr t (foldArray leaf arr obj ts)
  | .object ps => obj t (foldObject leaf arr obj ps)
termination_by structural t

def Tree.foldArray {α : Type u} (leaf : Tree → JSString → Value → α)
    (arr : Tree → List α → α) (obj : Tree → List (JSString × α) → α) (ts : List Tree) : List α :=
  match ts with
  | [] => []
  | t :: rest => Tree.fold leaf arr obj t :: foldArray leaf arr obj rest
termination_by structural ts

def Tree.foldObject {α : Type u} (leaf : Tree → JSString → Value → α)
    (arr : Tree → List α → α) (obj : Tree → List (JSString × α) → α)
    (ps : List (JSString × Tree)) : List (JSString × α) :=
  match ps with
  | [] => []
  | (k,t) :: rest => (k,Tree.fold leaf arr obj t) :: foldObject leaf arr obj rest
termination_by structural ps
end

/-- JSON's branch of ArrayAccumulation. Evaluation of each member precedes
definition of its array index. No elisions or spread are admitted. -/
def evalArray (r : Realm) (items : List (Program Value)) : Program Value := do
  let arr ← arrayCreate r 0
  for (item,i) in items.zipIdx do
    let v ← item
    createDataPropertyOrThrow arr (← indexKey i) v
  return .object arr

/-- ParseJSON suppresses the prototype setter semantics of "__proto__".
Overwritten members are evaluated and defined in their original positions. -/
def evalObject (r : Realm) (fields : List (JSString × Program Value)) : Program Value := do
  let obj ← ordinaryObjectCreate (some r.objectProto)
  for (k,item) in fields do
    createDataPropertyOrThrow obj (.str k) (← item)
  return .object obj

def evaluateTree (r : Realm) : Tree → Program Value :=
  Tree.fold (fun _ _ v => .done v) (fun _ => evalArray r) (fun _ => evalObject r)

structure ParseResult where
  tree : Tree
  value : Value

def evaluateDocument (r : Realm) (doc : Option Tree) : Program ParseResult := do
  let some tree := doc | .raise .syntaxError
  return ⟨tree,← evaluateTree r tree⟩

def parseJSON (r : Realm) (text : JSString) : Program ParseResult :=
  evaluateDocument r (Parser.document r.options.roundUp text)

structure ParseRecord where
  node : Tree
  name : JSString
  value : Value
  elements : List ParseRecord := []
  entries : List ParseRecord := []

abbrev Snapshot := JSString → Value → Program ParseRecord

def indexName (i : Nat) : Program JSString := do
  let .str k ← indexKey i | required none
  return k

def arraySnapshot (r : Realm) (tree : Tree) (items : List Snapshot) : Snapshot :=
  fun name value => do
    let .object o := value | required none
    unless ← isArray value do return ← required none
    -- The length comparison is an informative assertion. The loop bound
    -- comes from the source nodes, even at the array-index boundary.
    let _ ← lengthOfArrayLike r o
    let mut elements := []
    for (make,i) in items.zipIdx do
      let k ← indexName i
      let recd ← make k (← get o (.str k))
      elements := recd :: elements
    return {node := tree,name,value,elements := elements.reverse}

def ownNames (r : Realm) (obj : ObjectId) : Program (List JSString) := do
  let keys ← enumerableOwnProperties r obj .key
  keys.mapM fun v => do
    let .string k := v | required none
    return k

def lastDefinition {α : Type u} (fields : List (JSString × α)) (k : JSString) : Option α :=
  (fields.reverse.find? (fun field => field.1 == k)).map Prod.snd

def objectSnapshot (r : Realm) (tree : Tree) (fields : List (JSString × Snapshot)) : Snapshot :=
  fun name value => do
    let .object o := value | required none
    if ← isArray value then return ← required none
    let mut entries := []
    for k in ← ownNames r o do
      let some make := lastDefinition fields k | return ← required none
      let recd ← make k (← get o (.str k))
      entries := recd :: entries
    return {node := tree,name,value,entries := entries.reverse}

def createJSONParseRecord (r : Realm) (tree : Tree) : Snapshot :=
  tree.fold (fun t _ _ name value => return {node := t,name,value})
    (arraySnapshot r) (objectSnapshot r)

namespace Revive

/-- A frame retains the value fetched before descending. Each child gets
a fresh Get, even if an earlier reviver changed or removed the property. -/
structure Caller where
  holder : ObjectId
  name : JSString
  value : Value
  context : ObjectId

inductive Children where
  | elements (obj : ObjectId) (index length : Nat) (records : List ParseRecord)
  | entries (obj : ObjectId) (keys : List JSString) (records : List ParseRecord)
  | leaf

structure Continuation where
  caller : Caller
  remaining : Children
  holder : ObjectId
  name : JSString

inductive Operation where
  | visit (holder : ObjectId) (name : JSString) (record : Option ParseRecord)
  | walk (caller : Caller) (remaining : Children)
  | deliver (v : Value)

abbrev State := Operation × List Continuation

def corresponding (record : Option ParseRecord) (v : Value) : Option ParseRecord :=
  record.filter (fun snap => snap.value.sameValue v)

def visit (r : Realm) (holder : ObjectId) (name : JSString) (record : Option ParseRecord) :
    Program Operation := do
  let value ← get holder (.str name)
  let context ← ordinaryObjectCreate (some r.objectProto)
  let matching := corresponding record value
  let caller : Caller := ⟨holder,name,value,context⟩
  match value with
  | .object obj =>
    if ← isArray value then
      let len ← lengthOfArrayLike r obj
      let elements := (matching.map ParseRecord.elements).getD []
      return .walk caller (.elements obj 0 len elements)
    let keys ← ownNames r obj
    let entries := (matching.map ParseRecord.entries).getD []
    return .walk caller (.entries obj keys entries)
  | _ =>
    if let some snap := matching then
      let .atom source _ := snap.node | return ← required none
      createDataPropertyOrThrow context (key "source") (.string source)
    return .walk caller .leaf

def applyResult (holder : ObjectId) (name : JSString) (v : Value) : Program Unit := do
  let _ ← if v = .undefined then invoke holder (.delete (.str name))
           else createDataProperty holder (.str name) v
  return

def transition (r : Realm) (reviver : ObjectId) (s : State) : Program (State ⊕ Value) := do
  let (op,stack) := s
  match op with
  | .visit holder name record => return .inl (← visit r holder name record,stack)
  | .walk caller remaining =>
    match remaining with
    | .elements o i len records =>
      if i < len then
        let k ← indexName i
        let parent := Continuation.mk caller (.elements o (i+1) len records) o k
        return .inl (.visit o k records[i]?,parent :: stack)
    | .entries o (k :: ks) records =>
      let record := records.find? (fun recd => recd.name == k)
      let parent := Continuation.mk caller (.entries o ks records) o k
      return .inl (.visit o k record,parent :: stack)
    | _ => pure ()
    let v ← call (.object reviver) (.object caller.holder)
      [.string caller.name,caller.value,.object caller.context]
    return .inl (.deliver v,stack)
  | .deliver v =>
    match stack with
    | [] => return .inr v
    | p :: more =>
      applyResult p.holder p.name v
      return .inl (.walk p.caller p.remaining,more)

end Revive

def internalizeJSONProperty (r : Realm) (holder : ObjectId) (name : JSString)
    (reviver : ObjectId) (record : Option ParseRecord) : Program Value :=
  Program.repeatFrom (Revive.Operation.visit holder name record,[]) (Revive.transition r reviver)

def parse (r : Realm) (text reviver : Value) : Program Value := do
  let s ← interpret (toJSString r.options text)
  let result ← parseJSON r s
  unless ← isCallable reviver do return result.value
  let .object f := reviver | required none
  let root ← ordinaryObjectCreate (some r.objectProto)
  createDataPropertyOrThrow root (.str JSString.empty) result.value
  let snapshot ← createJSONParseRecord r result.tree JSString.empty result.value
  internalizeJSONProperty r root JSString.empty f (some snapshot)

namespace Script
open Grammar

def mergeLevels {α : Type} : List (List α) → List (List α) → List (List α)
  | [],ys => ys
  | xs,[] => xs
  | x :: xs,y :: ys => (x ++ y) :: mergeLevels xs ys

/-- Breadth-first order generated by merging the ordered child levels.
The flag records whether the immediate parent is a UnaryExpression. -/
def searchLevels (rootNode : Node) : List (List (Node × Bool)) :=
  (rootNode.fold (α := Bool → List (List (Node × Bool))) fun n children parentUnary =>
    let next := n.symbol == some .UnaryExpression
    [(n,parentUnary)] :: children.foldr (fun child levels => mergeLevels (child next) levels) []) false

def shallowestContainedJSONValue (rootNode : Node) : Option Node := Id.run do
  let mut unary := none
  for (node,parentUnary) in (searchLevels rootNode).flatten do
    match node.symbol with
    | some .UnaryExpression => unless parentUnary do unary := some node
    | some .NumericLiteral => return unary
    | some .StringLiteral | some .BooleanLiteral | some .NullLiteral
    | some .ObjectLiteral | some .ArrayLiteral => return some node
    | _ => pure ()
  return none

def jsonArrayLiteralContentNodes (tree : Node) : List Node :=
  tree.fold fun n children =>
    match n.symbol with
    | some .ArrayLiteral | some .ElementList => children.flatten
    | some .AssignmentExpression => [n]
    | _ => []

inductive Piece where
  | terminal (spelling : List Nat)
  | value (t : Tree)
  | elements (xs : List Tree)
  | properties (ps : List (JSString × Tree))

def sourceString (n : Node) : Option JSString :=
  fromUnits ((sourceText n.span).flatMap UTF16.encode)

def combine (node : Node) (nt : NT) (xs : List Piece) : Option Piece := do
  match nt,xs with
  | .UnaryExpression,[.terminal [45],.value (.atom _ (.number n))] =>
    return .value (.atom (← sourceString node) (.number n.unaryMinus))
  | .ArrayLiteral,[.terminal [91],.terminal [93]] => return .value (.array [])
  | .ArrayLiteral,[.terminal [91],.elements items,.terminal [93]] => return .value (.array items)
  | .ElementList,[.value v] => return .elements [v]
  | .ElementList,[.elements items,.terminal [44],.value v] => return .elements (items ++ [v])
  | .ObjectLiteral,[.terminal [123],.terminal [125]] => return .value (.object [])
  | .ObjectLiteral,[.terminal [123],.properties ps,.terminal [125]] => return .value (.object ps)
  | .PropertyDefinition,[.value (.atom _ (.string k)),.terminal [58],.value v] =>
    return .properties [(k,v)]
  | .PropertyDefinitionList,[.properties ps,.terminal [44],.properties qs] =>
    return .properties (ps ++ qs)
  | .CoverParenthesizedExpressionAndArrowParameterList,[.terminal [40],.value v,.terminal [41]]
  | .ParenthesizedExpression,[.terminal [40],.value v,.terminal [41]]
  | .ExpressionStatement,[.value v,.terminal [59]] => return .value v
  | _,[x] => return x
  | _,_ => none

def project (choice : NumericText.Choice) (node : Node) : Option Tree := do
  let some typed := shallowestContainedJSONValue node | none
  let .value t ← (typed.fold (α := Option Piece) fun n below => do
    match n with
    | .terminal _ => return .terminal n.text
    | .token .. => return .value (.atom (← sourceString n) (← literalValue choice false n))
    | .production nt .. => combine n nt (← below.mapM id))
    | none
  return t

def wrapped (s : JSString) : Source :=
  40 :: UTF16.stringToCodePoints s ++ [41,59]

/-- The grammar-based route requires a real lexical scan and Script
derivation over the exact source wrapped by ParseJSON. -/
structure Witness (s : JSString) where
  config : Config
  scriptGoal : config.moduleGoal = false
  contexts : List (Bool × Bool)
  tokens : Grammar.Stream
  scan : tokenizes config contexts (wrapped s) tokens
  derivation : Parse config .Script [] tokens

def checked (r : Realm) (s : JSString) (w : Witness s) : Program ParseResult := do
  unless (Parser.document r.options.roundUp s).isSome do return ← .raise .syntaxError
  let some t := project r.options.roundUp (root w.derivation) | required none
  return ⟨t,← evaluateTree r t⟩

/-- Comparison for a particular derivation. JSONScript.checked_text
constructs such a witness for every ECMA-404 text. -/
theorem agree (r : Realm) (s : JSString) (w : Witness s) (t : Tree)
    (grammar : project r.options.roundUp (root w.derivation) = some t)
    (doc : Parser.document r.options.roundUp s = some t) :
    checked r s w = parseJSON r s := by
  unfold checked parseJSON
  rw [doc,grammar]
  rfl

end Script
end Ecma262.Runtime.JSON
