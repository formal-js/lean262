module

public import Ecma262.Runtime.FunctionExecution
public import Ecma262.Grammar.Chart.Total
public import Ecma262.Runtime.RealmLayout

@[expose] public section

/-!
# Printing IR as Lean terms

The data lowering produces plain data, so its result can be stated in Lean and
checked against the lowering by the kernel: `compileFunctionData r slots opts =
.ok code`. This module prints lowered code as Lean source text for such checks.

The IR shares parse nodes with its source: a function definition keeps its
parameters and body as `OrdinaryFunctionSyntax`, a template keeps its literal.
A `Table` says how the source tree was printed (its tokens, and the names given
to subtrees), and the printer refers to the same tokens and names. The kernel
then compares shared subtrees by name instead of by structure.

Constructs whose lowering is still a closure cannot be printed; the printer
reports them as `.error`.
-/

namespace Ecma262.Runtime.IR.Export
open Grammar

deriving instance Repr for NT
deriving instance Repr for Param

abbrev Out := Except String String

/-- All grammar parameters, to print an environment by the parameters it sets. -/
def params : List Param :=
  [.Await,.Default,.Extended,.In,.NamedCaptureGroups,.Pattern,.Return,.Sep,.Tagged,.UnicodeMode,
   .UnicodeSetsMode,.Using,.Yield]

theorem mem_params (p : Param) : p ∈ params := by cases p <;> decide

/-- Constructor name of a value of an enumeration with a derived `Repr`. -/
def ctorName [Repr α] (a : α) : String :=
  "." ++ (((reprStr a).splitOn ".").getLast?.getD "")

def list (f : α → String) (xs : List α) : String :=
  "[" ++ ", ".intercalate (xs.map f) ++ "]"

def listM (f : α → Out) (xs : List α) : Out := do
  return "[" ++ ", ".intercalate (← xs.mapM f) ++ "]"

def option (f : α → String) : Option α → String
  | none => "none"
  | some a => "(some " ++ f a ++ ")"

def optionM (f : α → Out) : Option α → Out
  | none => pure "none"
  | some a => do return "(some " ++ (← f a) ++ ")"

def bool (b : Bool) : String := if b then "true" else "false"

def nats (xs : List Nat) : String := list toString xs

def fins (xs : List (Fin n)) : String := nats (xs.map Fin.val)

def jsString (s : JSString) : String := "⟨" ++ fins s.val ++ ", by decide⟩"

def int (z : Int) : String := if z < 0 then "(" ++ toString z ++ ")" else toString z

def number : Number → String
  | .nan => ".nan"
  | .inf neg => "(.inf " ++ bool neg ++ ")"
  | .finite neg m => "(.finite " ++ bool neg ++ " ⟨" ++ toString m.val ++ ", by decide⟩)"

def value : Value → Out
  | .undefined => pure ".undefined"
  | .null => pure ".null"
  | .boolean b => pure ("(.boolean " ++ bool b ++ ")")
  | .string s => pure ("(.string " ++ jsString s ++ ")")
  | .number n => pure ("(.number " ++ number n ++ ")")
  | .bigint z => pure ("(.bigint " ++ int z ++ ")")
  | .symbol _ | .object _ => throw "a symbol or object value"

def token (t : Token) : String :=
  "⟨" ++ fins t.text ++ ", " ++ bool t.lineBefore ++ ", " ++ fins t.leading ++ "⟩"

def envOf (ρ : Env) : String := "(envOf " ++ list ctorName (params.filter ρ) ++ ")"

/-- Structural equality of parse nodes. Environments are compared on every
parameter. -/
partial def sameNode : Node → Node → Bool
  | .terminal a, .terminal b => a.length == b.length && (a.zip b).all fun (x,y) =>
      x.text == y.text && x.lineBefore == y.lineBefore && x.leading == y.leading
  | .token nt t cs, .token nt' t' cs' =>
    nt == nt' && sameNode (.terminal [t]) (.terminal [t']) && cs.length == cs'.length &&
      (cs.zip cs').all fun (x,y) => sameNode x y
  | .production nt ts ρ cs, .production nt' ts' ρ' cs' =>
    nt == nt' && sameNode (.terminal ts) (.terminal ts') && params.all (fun p => ρ p == ρ' p) &&
      cs.length == cs'.length && (cs.zip cs').all fun (x,y) => sameNode x y
  | _, _ => false

/-- How the source was printed: its token stream, printed as `toks` with
slices `sp i n` and single tokens `tk i`, and the names of printed subtrees.
The lowering extends the path of the function's site, so `base`, if
given, names that path and is printed in its place at the end of each path. -/
structure Table where
  toks : Array Token
  named : List (Node × String) := []
  /-- Printed forms of the source texts of named functions. -/
  sources : List (Source × String) := []
  base : Option String := none
  /-- The variable that names the field of a field initializer's code. -/
  fieldName : Option String := none

def Table.path (t : Table) (p : List Nat) : String :=
  match t.base with
  | none => nats p
  | some b => "(" ++ " :: ".intercalate (p.map toString ++ [b]) ++ ")"

def Table.lookup (t : Table) (n : Node) : Option String :=
  (t.named.find? fun (m,_) => sameNode m n).map Prod.snd

/-- The offset of a span in the token stream. -/
def Table.offset (t : Table) (span : Stream) : Option Nat :=
  if span.isEmpty then some 0 else
  (List.range (t.toks.size + 1 - span.length)).find? fun i =>
    sameNode (.terminal ((t.toks.toList.drop i).take span.length)) (.terminal span)

def Table.span (t : Table) (span : Stream) : String :=
  match t.offset span with
  | some i => "(sp " ++ toString i ++ " " ++ toString span.length ++ ")"
  | none => list token span

def Table.tokenAt (t : Table) (tok : Token) : String :=
  match t.offset [tok] with
  | some i => "(tk " ++ toString i ++ ")"
  | none => token tok

/-- Print a node, referring to named subtrees by name. -/
partial def Table.node (t : Table) (n : Node) : String :=
  match t.lookup n with
  | some name => name
  | none => match n with
    | .terminal ts => "(.terminal " ++ t.span ts ++ ")"
    | .token nt tok cs => "(.token " ++ ctorName nt ++ " " ++ t.tokenAt tok ++ " " ++ list t.node cs ++ ")"
    | .production nt ts ρ cs =>
      "(.production " ++ ctorName nt ++ " " ++ t.span ts ++ " " ++ envOf ρ ++ " " ++ list t.node cs ++ ")"

def binaryOp : BinaryOp → String
  | .pow => ".pow" | .mul => ".mul" | .div => ".div" | .rem => ".rem" | .add => ".add"
  | .sub => ".sub" | .shl => ".shl" | .shr => ".shr" | .ushr => ".ushr" | .band => ".band"
  | .bxor => ".bxor" | .bor => ".bor"

def comparisonOp : ComparisonOp → String
  | .lt => ".lt" | .le => ".le" | .gt => ".gt" | .ge => ".ge" | .instanceOf => ".instanceOf"
  | .member => ".member" | .equal => ".equal" | .notEqual => ".notEqual" | .strict => ".strict"
  | .notStrict => ".notStrict"

def logical : Logical → String
  | .and => ".and" | .or => ".or" | .coalesce => ".coalesce"

def unary : Unary → String
  | .delete => ".delete" | .void => ".void" | .typeOf => ".typeOf" | .plus => ".plus"
  | .minus => ".minus" | .complement => ".complement" | .negation => ".negation"

def sourceFlags (f : SourceFlags) : String := "⟨" ++ bool f.moduleGoal ++ ", " ++ bool f.annexB ++ "⟩"

/-- The source text of a function or class, by name if it was printed. -/
def Table.source (t : Table) (src : Source) : String :=
  ((t.sources.find? (·.1 == src)).map Prod.snd).getD (fins src)

/-- A function definition shares its source text and parse nodes with the
tree it was lowered from. -/
def functionSyntax (t : Table) (f : OrdinaryFunctionSyntax) : String :=
  let source := t.source f.source
  "⟨" ++ source ++ ", " ++ t.node f.params ++ ", " ++ t.node f.body ++ ", " ++ bool f.strict ++
    ", " ++ bool f.asynchronous ++ ", " ++ t.path f.path ++ ", " ++ sourceFlags f.sourceFlags ++ "⟩"

def methodKind : MethodKind → String
  | .ordinary => ".ordinary" | .asynchronous => ".asynchronous" | .getter => ".getter"
  | .setter => ".setter"

mutual
partial def code (t : Table) : Code → Out
  | .literal v => do return "(.literal " ++ (← value v) ++ ")"
  | .decimal ds => pure ("(.decimal " ++ nats ds ++ ")")
  | .missingString => pure ".missingString"
  | .identifier s strict => pure ("(.identifier " ++ jsString s ++ " " ++ bool strict ++ ")")
  | .oversizedIdentifier => pure ".oversizedIdentifier"
  | .this => pure ".this"
  | .newTarget => pure ".newTarget"
  | .importMeta => pure ".importMeta"
  | .importCall x => do return "(.importCall " ++ (← code t x) ++ ")"
  | .importCallWith x y => do return "(.importCallWith " ++ (← code t x) ++ " " ++ (← code t y) ++ ")"
  | .conditional x y z => do
    return "(.conditional " ++ (← code t x) ++ " " ++ (← code t y) ++ " " ++ (← code t z) ++ ")"
  | .comma x y => do return "(.comma " ++ (← code t x) ++ " " ++ (← code t y) ++ ")"
  | .binary x op y => do return "(.binary " ++ (← code t x) ++ " " ++ binaryOp op ++ " " ++ (← code t y) ++ ")"
  | .compare x op y => do
    return "(.compare " ++ (← code t x) ++ " " ++ comparisonOp op ++ " " ++ (← code t y) ++ ")"
  | .logical x op y => do return "(.logical " ++ (← code t x) ++ " " ++ logical op ++ " " ++ (← code t y) ++ ")"
  | .privateIn s y => do return "(.privateIn " ++ jsString s ++ " " ++ (← code t y) ++ ")"
  | .assign x w n y => do
    return "(.assign " ++ (← code t x) ++ " " ++ bool w ++ " " ++ option jsString n ++ " " ++ (← code t y) ++ ")"
  | .logicalAssign x n op y => do
    return "(.logicalAssign " ++ (← code t x) ++ " " ++ option jsString n ++ " " ++ logical op ++ " " ++
      (← code t y) ++ ")"
  | .compoundAssign x w op y => do
    return "(.compoundAssign " ++ (← code t x) ++ " " ++ bool w ++ " " ++ binaryOp op ++ " " ++ (← code t y) ++ ")"
  | .update x w i p => do
    return "(.update " ++ (← code t x) ++ " " ++ bool w ++ " " ++ bool i ++ " " ++ bool p ++ ")"
  | .unary op x => do return "(.unary " ++ unary op ++ " " ++ (← code t x) ++ ")"
  | .newBare x => do return "(.newBare " ++ (← code t x) ++ ")"
  | .new x as => do return "(.new " ++ (← code t x) ++ " " ++ (← listM (arg t) as) ++ ")"
  | .superCall as => do return "(.superCall " ++ (← listM (arg t) as) ++ ")"
  | .call x as s tail => do
    return "(.call " ++ (← code t x) ++ " " ++ (← listM (arg t) as) ++ " " ++ bool s ++ " " ++ bool tail ++ ")"
  | .expressionKey x k s => do
    return "(.expressionKey " ++ (← code t x) ++ " " ++ (← code t k) ++ " " ++ bool s ++ ")"
  | .identifierKey x n s => do
    return "(.identifierKey " ++ (← code t x) ++ " " ++ jsString n ++ " " ++ bool s ++ ")"
  | .unavailableKey x s => do return "(.unavailableKey " ++ (← code t x) ++ " " ++ bool s ++ ")"
  | .privateKey x n => do return "(.privateKey " ++ (← code t x) ++ " " ++ jsString n ++ ")"
  | .superExpressionKey k s => do return "(.superExpressionKey " ++ (← code t k) ++ " " ++ bool s ++ ")"
  | .superIdentifierKey n s => pure ("(.superIdentifierKey " ++ jsString n ++ " " ++ bool s ++ ")")
  | .superUnavailableKey s => pure ("(.superUnavailableKey " ++ bool s ++ ")")
  | .optionalChain x f rs => do
    return "(.optionalChain " ++ (← code t x) ++ " " ++ (← step t f) ++ " " ++ (← listM (step t) rs) ++ ")"
  | .yield x d => do return "(.yield " ++ (← code t x) ++ " " ++ bool d ++ ")"
  | .yieldEmpty => pure ".yieldEmpty"
  | .await x => do return "(.await " ++ (← code t x) ++ ")"
  | .function f b => pure ("(.function " ++ functionSyntax t f ++ " " ++ option jsString b ++ ")")
  | .arrow f => pure ("(.arrow " ++ functionSyntax t f ++ ")")
  | .generator f b => pure ("(.generator " ++ functionSyntax t f ++ " " ++ option jsString b ++ ")")
  | .regExp n => pure ("(.regExp " ++ t.node n ++ ")")
  | .template n xs => do return "(.template " ++ t.node n ++ " " ++ (← listM (code t) xs) ++ ")"
  | .taggedTemplate x p n xs tail => do
    return "(.taggedTemplate " ++ (← code t x) ++ " " ++ t.path p ++ " " ++ t.node n ++ " " ++
      (← listM (code t) xs) ++ " " ++ bool tail ++ ")"
  | .array items => do return "(.array " ++ (← listM (element t) items) ++ ")"
  | .object items json => do return "(.object " ++ (← listM (property t) items) ++ " " ++ bool json ++ ")"
  | .destructure p x => do return "(.destructure " ++ (← pattern t p) ++ " " ++ (← code t x) ++ ")"
  | .class src h es flags b => do
    return "(.class " ++ t.source src ++ " " ++ (← optionM (code t) h) ++ " " ++
      (← listM (classElement t) es) ++ " " ++ sourceFlags flags ++ " " ++ option jsString b ++ ")"

partial def arg (t : Table) : Arg → Out
  | .single x => do return "(.single " ++ (← code t x) ++ ")"
  | .spread x => do return "(.spread " ++ (← code t x) ++ ")"

partial def step (t : Table) : Step → Out
  | .call as tail => do return "(.call " ++ (← listM (arg t) as) ++ " " ++ bool tail ++ ")"
  | .computed k s => do return "(.computed " ++ (← code t k) ++ " " ++ bool s ++ ")"
  | .named n s => pure ("(.named " ++ jsString n ++ " " ++ bool s ++ ")")
  | .unavailableName s => pure ("(.unavailableName " ++ bool s ++ ")")
  | .privateName n => pure ("(.privateName " ++ jsString n ++ ")")

partial def element (t : Table) : Element → Out
  | .elision n => pure ("(.elision " ++ toString n ++ ")")
  | .single x => do return "(.single " ++ (← code t x) ++ ")"
  | .spread x => do return "(.spread " ++ (← code t x) ++ ")"

partial def propName (t : Table) : PropName → Out
  | .text s => pure ("(.text " ++ jsString s ++ ")")
  | .unavailable => pure ".unavailable"
  | .numeric v => do return "(.numeric " ++ (← value v) ++ ")"
  | .decimal ds => pure ("(.decimal " ++ nats ds ++ ")")
  | .computed x => do return "(.computed " ++ (← code t x) ++ ")"

partial def property (t : Table) : Property → Out
  | .shorthand s x => do return "(.shorthand " ++ jsString s ++ " " ++ (← code t x) ++ ")"
  | .oversizedShorthand _ => throw "an oversized shorthand property"
  | .pair k x => do return "(.pair " ++ (← propName t k) ++ " " ++ (← code t x) ++ ")"
  | .spread x => do return "(.spread " ++ (← code t x) ++ ")"
  | .method f k kind => do
    return "(.method " ++ functionSyntax t f ++ " " ++ (← propName t k) ++ " " ++ methodKind kind ++ ")"
  | .generatorMethod f k => do
    return "(.generatorMethod " ++ functionSyntax t f ++ " " ++ (← propName t k) ++ ")"

partial def methodKey (t : Table) : MethodKey → Out
  | .property k => do return "(.property " ++ (← propName t k) ++ ")"
  | .privateIdentifier d => pure ("(.privateIdentifier " ++ jsString d ++ ")")

partial def member (t : Table) : Member → Out
  | .method f k kind => do
    return "(.method " ++ functionSyntax t f ++ " " ++ (← methodKey t k) ++ " " ++ methodKind kind ++ ")"
  | .generatorMethod f k => do
    return "(.generatorMethod " ++ functionSyntax t f ++ " " ++ (← methodKey t k) ++ ")"
  | .field k init p => do
    return "(.field " ++ (← methodKey t k) ++ " " ++ option t.node init ++ " " ++ t.path p ++ ")"
  | .block body p => pure ("(.block " ++ t.node body ++ " " ++ t.path p ++ ")")
  | .empty => pure ".empty"

partial def classElement (t : Table) : ClassElement → Out
  | .mk n m => do return "(.mk " ++ t.node n ++ " " ++ (← member t m) ++ ")"

partial def pattern (t : Table) : Pattern → Out
  | .object strict items rest => do
    return "(.object " ++ bool strict ++ " " ++ (← listM (patProperty t) items) ++ " " ++
      (← optionM (target t) rest) ++ ")"
  | .array strict items trailing rest => do
    return "(.array " ++ bool strict ++ " " ++ (← listM (patEntry t) items) ++ " " ++
      toString trailing ++ " " ++ (← optionM (target t) rest) ++ ")"

partial def target (t : Table) : Target → Out
  | .bindingName n => pure ("(.bindingName " ++ jsString n ++ ")")
  | .binding p => do return "(.binding " ++ (← pattern t p) ++ ")"
  | .expression x n => do return "(.expression " ++ (← code t x) ++ " " ++ option jsString n ++ ")"
  | .assignment p => do return "(.assignment " ++ (← pattern t p) ++ ")"

partial def patElement (t : Table) : PatElement → Out
  | .mk target' init => do return "(.mk " ++ (← target t target') ++ " " ++ (← optionM (code t) init) ++ ")"

partial def patProperty (t : Table) : PatProperty → Out
  | .mk k e => do return "(.mk " ++ (← propName t k) ++ " " ++ (← patElement t e) ++ ")"

partial def patEntry (t : Table) : PatEntry → Out
  | .mk n e => do return "(.mk " ++ toString n ++ " " ++ (← patElement t e) ++ ")"
end

def exprTarget (t : Syntax.Target) : String :=
  match t with | .simple => ".simple" | .webCompat => ".webCompat" | .invalid => ".invalid"

/-- An expression with the static semantics recorded beside its code. -/
def expr (t : Table) (x : Expr) : Out := do
  if x.oversizedIdentifier.isSome then throw "an oversized identifier"
  return "{code := " ++ (← code t x.code) ++ ", target := " ++ exprTarget x.target ++
    ", identifier := " ++ option jsString x.identifier ++ ", isIdentifierRef := " ++
    bool x.isIdentifierRef ++ ", privateRef := " ++ bool x.privateRef ++
    ", functionDefinition := " ++ bool x.functionDefinition ++ "}"

def functionDecl (t : Table) : FunctionDecl → String
  | .ordinary f n => "(.ordinary " ++ functionSyntax t f ++ " " ++ jsString n ++ ")"
  | .generator f b => "(.generator " ++ functionSyntax t f ++ " " ++ option jsString b ++ ")"

def varDecl (t : Table) : VarDecl → String
  | .binding ns => "(.binding " ++ list jsString ns ++ ")"
  | .function n d => "(.function " ++ jsString n ++ " " ++ functionDecl t d ++ ")"

def blockDecl (t : Table) : BlockDecl → String
  | .lexical ns c => "(.lexical " ++ list jsString ns ++ " " ++ bool c ++ ")"
  | .function n d => "(.function " ++ jsString n ++ " " ++ functionDecl t d ++ ")"

def dispose : Dispose → String
  | .sync => ".sync"
  | .async => ".async"

def binding (t : Table) : Binding → Out
  | .identifier n init => do return "(.identifier " ++ jsString n ++ " " ++ (← optionM (code t) init) ++ ")"
  | .pattern x p => do return "(.pattern " ++ (← code t x) ++ " " ++ (← pattern t p) ++ ")"

def catchParam (t : Table) : CatchParam → Out
  | .binding n => pure ("(.binding " ++ jsString n ++ ")")
  | .pattern ns p => do return "(.pattern " ++ list jsString ns ++ " " ++ (← pattern t p) ++ ")"

def forTarget (t : Table) : ForTarget → Out
  | .reference x w => do return "(.reference " ++ (← code t x) ++ " " ++ bool w ++ ")"
  | .binding n s => pure ("(.binding " ++ jsString n ++ " " ++ bool s ++ ")")
  | .lexical n c s d => pure ("(.lexical " ++ jsString n ++ " " ++ bool c ++ " " ++ bool s ++ " " ++
      option dispose d ++ ")")
  | .pattern p => do return "(.pattern " ++ (← pattern t p) ++ ")"
  | .lexicalPattern ns c d p => do
    return "(.lexicalPattern " ++ list jsString ns ++ " " ++ bool c ++ " " ++ option dispose d ++ " " ++
      (← pattern t p) ++ ")"

def iteration : Iteration → String
  | .enumerate => ".enumerate"
  | .iterate => ".iterate"
  | .asyncIterate => ".asyncIterate"

def completion : Completion → Out
  | .normal v => do return "(.normal " ++ (← optionM value v) ++ ")"
  | .throw v => do return "(.throw " ++ (← value v) ++ ")"
  | .returnValue v => do return "(.returnValue " ++ (← value v) ++ ")"
  | .breakLoop v l => do return "(.breakLoop " ++ (← optionM value v) ++ " " ++ option jsString l ++ ")"
  | .continueLoop v l => do
    return "(.continueLoop " ++ (← optionM value v) ++ " " ++ option jsString l ++ ")"

mutual
partial def stmt (t : Table) : Stmt → Out
  | .empty => pure ".empty"
  | .done c => do return "(.done " ++ (← completion c) ++ ")"
  | .expression x => do return "(.expression " ++ (← code t x) ++ ")"
  | .sequence xs => do return "(.sequence " ++ (← listM (stmt t) xs) ++ ")"
  | .lexical s d items => do
    return "(.lexical " ++ bool s ++ " " ++ option dispose d ++ " " ++ (← listM (binding t) items) ++ ")"
  | .variables s items => do return "(.variables " ++ bool s ++ " " ++ (← listM (binding t) items) ++ ")"
  | .block ds xs l => do
    return "(.block " ++ list (blockDecl t) ds ++ " " ++ (← listM (stmt t) xs) ++ " " ++ bool l ++ ")"
  | .ifThen x y => do return "(.ifThen " ++ (← code t x) ++ " " ++ (← stmt t y) ++ ")"
  | .ifElse x y z => do return "(.ifElse " ++ (← code t x) ++ " " ++ (← stmt t y) ++ " " ++ (← stmt t z) ++ ")"
  | .with x s => do return "(.with " ++ (← code t x) ++ " " ++ (← stmt t s) ++ ")"
  | .labelled l => do return "(.labelled " ++ (← labelled t l) ++ ")"
  | .switch x ds cs l => do
    return "(.switch " ++ (← code t x) ++ " " ++ list (blockDecl t) ds ++ " " ++ (← cases t cs) ++ " " ++
      bool l ++ ")"
  | .debugger => pure ".debugger"
  | .break l => pure ("(.break " ++ option jsString l ++ ")")
  | .continue l => pure ("(.continue " ++ option jsString l ++ ")")
  | .returnEmpty => pure ".returnEmpty"
  | .return x => do return "(.return " ++ (← code t x) ++ ")"
  | .returnAwait x => do return "(.returnAwait " ++ (← code t x) ++ ")"
  | .throw x => do return "(.throw " ++ (← code t x) ++ ")"
  | .try b h f => do
    return "(.try " ++ (← stmt t b) ++ " " ++ (← optionM (catch_ t) h) ++ " " ++ (← optionM (stmt t) f) ++ ")"
  | .legacyFunction p n => pure ("(.legacyFunction " ++ t.path p ++ " " ++ jsString n ++ ")")
  | .classDeclaration src h es flags b => do
    return "(.classDeclaration " ++ t.source src ++ " " ++ (← optionM (code t) h) ++ " " ++
      (← listM (classElement t) es) ++ " " ++ sourceFlags flags ++ " " ++ option jsString b ++ ")"
  | .fieldInitializer _ x => do
    let some n := t.fieldName | throw "a field initializer outside its function"
    return "(.fieldInitializer " ++ n ++ " " ++ (← expr t x) ++ ")"
  | .exportDefault x => do return "(.exportDefault " ++ (← expr t x) ++ ")"

partial def labelled (t : Table) : Labelled → Out
  | .plain s => do return "(.plain " ++ (← stmt t s) ++ ")"
  | .label n l => do return "(.label " ++ jsString n ++ " " ++ (← labelled t l) ++ ")"
  | .while x s => do return "(.while " ++ (← code t x) ++ " " ++ (← stmt t s) ++ ")"
  | .doWhile s x => do return "(.doWhile " ++ (← stmt t s) ++ " " ++ (← code t x) ++ ")"
  | .for i x y s => do
    return "(.for " ++ (← forInit t i) ++ " " ++ (← optionM (code t) x) ++ " " ++ (← optionM (code t) y) ++
      " " ++ (← stmt t s) ++ ")"
  | .forInOf target x s k => do
    return "(.forInOf " ++ (← forTarget t target) ++ " " ++ (← code t x) ++ " " ++ (← stmt t s) ++ " " ++
      iteration k ++ ")"
  | .initializedForIn n x y s => do
    return "(.initializedForIn " ++ jsString n ++ " " ++ (← code t x) ++ " " ++ (← code t y) ++ " " ++
      (← stmt t s) ++ ")"

partial def forInit (t : Table) : ForInit → Out
  | .expression x => do return "(.expression " ++ (← optionM (code t) x) ++ ")"
  | .variables s => do return "(.variables " ++ (← stmt t s) ++ ")"
  | .lexical c ns s => do return "(.lexical " ++ bool c ++ " " ++ list jsString ns ++ " " ++ (← stmt t s) ++ ")"

partial def catch_ (t : Table) : Catch → Out
  | ⟨p,b⟩ => do return "⟨" ++ (← optionM (catchParam t) p) ++ ", " ++ (← stmt t b) ++ "⟩"

partial def clause (t : Table) : Clause → Out
  | ⟨x,s⟩ => do return "⟨" ++ (← code t x) ++ ", " ++ (← stmt t s) ++ "⟩"

partial def cases (t : Table) : Cases → Out
  | .clauses xs => do return "(.clauses " ++ (← listM (clause t) xs) ++ ")"
  | .withDefault xs d ys => do
    return "(.withDefault " ++ (← listM (clause t) xs) ++ " " ++ (← stmt t d) ++ " " ++ (← listM (clause t) ys) ++ ")"
end

def lexicalName (n : LexicalName) : String := "⟨" ++ jsString n.name ++ ", " ++ bool n.constant ++ "⟩"

def site (t : Table) (s : LegacyFunctions.Site) : String := "⟨" ++ t.path s.path ++ ", " ++ jsString s.name ++ "⟩"

def body (t : Table) (b : ScriptBody) : Out := do
  return "{code := " ++ (← stmt t b.code) ++ ",\n   lexical := " ++ list lexicalName b.lexical ++
    ",\n   variables := " ++ list (varDecl t) b.variables ++
    ",\n   usingDecl := " ++ bool b.usingDecl ++ ", freeBreak := " ++ bool b.freeBreak ++
    ", freeContinue := " ++ bool b.freeContinue ++
    ",\n   labelledRun := " ++ (← optionM (labelled t) b.labelledRun) ++
    ",\n   legacySites := " ++ list (site t) b.legacySites ++
    ",\n   blockScope := " ++ option (list (blockDecl t)) b.blockScope ++ "}"

def parameter (t : Table) : Parameter → Out
  | .mk n init rest => do return "(.mk " ++ jsString n ++ " " ++ (← optionM (code t) init) ++ " " ++ bool rest ++ ")"
  | .pattern p init rest => do
    return "(.pattern " ++ (← pattern t p) ++ " " ++ (← optionM (code t) init) ++ " " ++ bool rest ++ ")"

/-- Print the lowered code of a function. -/
def functionCode (t : Table) (c : FunctionCodeData) : Out := do
  return "⟨" ++ (← listM (parameter t) c.params) ++ ",\n  " ++ (← body t c.body) ++ "⟩"

/-! ## Lowering source text

The native entry points that turn source text into IR: parse a Script with
the verified chart parser, find its function declarations and lower each
with `compileFunctionData`. -/

/-- A function declaration of a Script, with its parse nodes. -/
structure Declaration where
  name : String
  node : Node
  params : Node
  body : Node

def codePoints (s : String) : Source :=
  s.toList.map fun c => ⟨c.val.toNat,by have := c.valid; omega⟩

def jsName (s : JSString) : String := String.ofList (s.val.map fun u => Char.ofNat u.val)

/-- Parse source text as a Script. -/
def parseScript (cfg : Config) (src : String) : Except String Node :=
  match Chart.totalReadSource cfg .Script [] rfl (codePoints src) with
  | .yes tree _ => .ok tree
  | .no _ => .error "the source is not a Script"

/-- The function declarations of a tree, outermost first. A declaration's
own nested declarations are not listed separately. -/
partial def declarations (n : Node) : List Declaration :=
  match n with
  | .production .FunctionDeclaration _ _ [_,binding,_,params,_,_,body,_] =>
    match identifierStringValue binding with
    | some name => [⟨jsName name,n,params,body⟩]
    | none => []
  | .production _ _ _ cs | .token _ _ cs => cs.flatMap declarations
  | .terminal _ => []

/-- The slots of a function object created for a declaration, as far as
the lowering reads them. -/
def slots (d : Declaration) (strict : Bool) (path : List Nat := []) (moduleGoal annexB := false) :
    FunctionSlots :=
  {sourceText := sourceText d.node.span, params := d.params, code := d.body, strict,
   thisMode := if strict then .strict else .global, scope := ⟨0⟩, privateEnv := none, origin := none,
   site := ⟨0,path⟩, sourceFlags := ⟨moduleGoal,annexB⟩}

/-- Lower a declaration's parameters and body. -/
def lower (r : Realm) (opts : ScriptSyntax.Options) (d : Declaration) (strict : Bool)
    (path : List Nat := []) (moduleGoal annexB := false) : Syntax.Translation FunctionCodeData :=
  compileFunctionData r (slots d strict path moduleGoal annexB) opts

/-- Class nodes in a tree, whose source texts the IR keeps. -/
partial def classNodes (n : Node) : List Node :=
  let below := n.children.flatMap classNodes
  if n.symbol == some .ClassExpression || n.symbol == some .ClassDeclaration then n :: below else below

/-- Method nodes in a tree, whose source texts the IR keeps. -/
partial def methodNodes (n : Node) : List Node :=
  let below := n.children.flatMap methodNodes
  if n.symbol.any [.MethodDefinition,.GeneratorMethod,.AsyncMethod,.AsyncGeneratorMethod].contains
  then n :: below else below

/-! ## Kernel checks of the lowering -/

/-- Function nodes nested in a tree, innermost first. -/
partial def functionNodes (n : Node) : List Node :=
  let below := n.children.flatMap functionNodes
  match n.symbol with
  | some .FunctionDeclaration | some .FunctionExpression | some .ArrowFunction
  | some .AsyncFunctionDeclaration | some .AsyncFunctionExpression | some .AsyncArrowFunction
  | some .GeneratorDeclaration | some .GeneratorExpression
  | some .AsyncGeneratorDeclaration | some .AsyncGeneratorExpression => below ++ [n]
  | _ => below

/-- The parameter and body nodes of a function node, as the lowering stores
them in `OrdinaryFunctionSyntax`. -/
def parts : Node → List Node
  | .production .ArrowFunction _ _ [params,_,body]
  | .production .AsyncArrowFunction _ _ [params,_,body] => [params,body]
  | .production .AsyncArrowFunction _ _ [_,params,_,body] => [params,body]
  | n => n.children.filter fun c =>
      c.symbol.any [.FormalParameters,.UniqueFormalParameters,.FunctionBody,.AsyncFunctionBody,
        .GeneratorBody,.AsyncGeneratorBody].contains

/-- The source goal and the strictness the source is parsed with. The checks
hold for every strictness of the function objects. -/
structure Options where
  strict : Bool := false
  moduleGoal : Bool := false

/-- The code of a function object: the parameter and body nodes stored in
its slots, and the other slots that the lowering reads. A field initializer
also reads the field's name. -/
structure Body where
  kind : String
  params : Node
  body : Node
  asynchronous : Bool := false
  field : Bool := false

def asyncBody (body : Node) : Bool :=
  body.symbol.any [.AsyncFunctionBody,.AsyncConciseBody,.AsyncGeneratorBody].contains

def child? (n : Node) (kinds : List NT) : Option Node :=
  n.children.find? fun c => c.symbol.any kinds.contains

/-- The function objects whose code is nested in a node, outermost first. -/
partial def nestedBodies (n : Node) : List Body :=
  let below (m : Node) := m.children.flatMap nestedBodies
  match n.symbol with
  | some .ArrowFunction | some .AsyncArrowFunction =>
    match parts n with
    | [params,body] =>
      let formals := match params with
        | .production .AsyncArrowHead _ _ [_,xs] => xs
        | _ => params
      ⟨"arrow",formals,body,asyncBody body,false⟩ :: below body
    | _ => below n
  | some .FunctionDeclaration | some .FunctionExpression | some .AsyncFunctionDeclaration
  | some .AsyncFunctionExpression | some .GeneratorDeclaration | some .GeneratorExpression
  | some .AsyncGeneratorDeclaration | some .AsyncGeneratorExpression
  | some .GeneratorMethod | some .AsyncMethod | some .AsyncGeneratorMethod =>
    match child? n [.FunctionBody,.AsyncFunctionBody,.GeneratorBody,.AsyncGeneratorBody] with
    | some body =>
      let params := (child? n [.FormalParameters,.UniqueFormalParameters]).getD emptyMethodParams
      (⟨(((n.symbol.map ctorName).getD ".function").drop 1).toString,params,body,asyncBody body,false⟩ : Body) ::
        (n.children.filter (!sameNode · body)).flatMap nestedBodies ++ below body
    | none => below n
  | some .MethodDefinition =>
    match child? n [.FunctionBody] with
    | some body =>
      let params := (child? n [.UniqueFormalParameters,.PropertySetParameterList]).getD
        emptyMethodParams
      (⟨"method",params,body,false,false⟩ : Body) ::
        (n.children.filter (!sameNode · body)).flatMap nestedBodies ++ below body
    | none => below n
  | some .FieldDefinition =>
    match n.children with
    | [key,init] => key.children.flatMap nestedBodies ++
        ⟨"field",emptyMethodParams,init,false,true⟩ :: below init
    | _ => below n
  | some .ClassStaticBlock =>
    match n.children[2]? with
    | some body => ⟨"staticBlock",emptyMethodParams,body,false,false⟩ :: below body
    | none => below n
  | _ => below n

/-- The choices of the realm, the source and the translation options that the
lowering reads besides the function's strictness: the browser flag, the
source's Annex B flag, and the `legacyCallTargets` and `legacyCatchVar`
options. -/
structure Profile where
  browser : Bool
  annexB : Bool
  calls : Bool
  catchVar : Bool
  deriving BEq

def bodySlots (b : Body) (strict moduleGoal annexB : Bool) : FunctionSlots :=
  {sourceText := [], params := b.params, code := b.body, strict,
   asynchronous := b.asynchronous, thisMode := if strict then .strict else .global,
   scope := ⟨0⟩, privateEnv := none, origin := none, site := ⟨0,[]⟩,
   sourceFlags := ⟨moduleGoal,annexB⟩,
   fieldInitializerName := if b.field then some (.inl (.str JSString.empty)) else none}

def lowerAt (r : Realm) (b : Body) (moduleGoal strict : Bool) (p : Profile) :
    Syntax.Translation FunctionCodeData :=
  compileFunctionData {r with browser := p.browser} (bodySlots b strict moduleGoal p.annexB)
    ⟨p.calls,p.catchVar⟩

def gap : Syntax.Gap → String
  | .syntaxError => ".syntaxError"
  | .stringLimit => ".stringLimit"
  | .unsupported none => "(.unsupported none)"
  | .unsupported (some nt) => "(.unsupported (some " ++ ctorName nt ++ "))"

def outcomeText (t : Table) : Syntax.Translation FunctionCodeData → Out
  | .ok c => functionCode t c
  | .error e => pure ("!" ++ gap e)

partial def containsCatchParameter (n : Node) : Bool :=
  n.symbol == some .CatchParameter || n.children.any containsCatchParameter

/-! ## The IR as a function of strictness

The printed IR of a function under each strictness is merged into one term in
a variable `strict`: where the two IRs differ only in Boolean literals, a
literal that is `false` in sloppy code and `true` in strict code is printed as
`strict` (the reverse as `!strict`). The kernel then checks the lowering once
with `strict` symbolic, since the lowering reads strictness only after the
syntactic test that decides whether it matters. Where the IRs differ in
anything else (a strict mode early error, the legacy declarations of sloppy
code), the check splits on `strict`. -/

def isNameChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.'

/-- Printed text as maximal runs of name characters and single other
characters; joining the tokens gives the text back. -/
def tokens (s : String) : List String :=
  let (acc,cur) := s.toList.foldl (init := ((#[] : Array String),"")) fun (acc,cur) c =>
    if isNameChar c then (acc,cur.push c)
    else ((if cur.isEmpty then acc else acc.push cur).push c.toString,"")
  (if cur.isEmpty then acc else acc.push cur).toList

/-- The printed IR in sloppy and in strict code as one term in `strict`, if
they differ only in Boolean literals. -/
def mergeStrict (sloppy strict : String) : Option String :=
  if sloppy == strict then some sloppy else
  let xs := tokens sloppy
  let ys := tokens strict
  if xs.length != ys.length then none else
  (xs.zip ys).foldlM (init := "") fun acc (x,y) =>
    if x == y then some (acc ++ x)
    else if x == "false" && y == "true" then some (acc ++ "strict")
    else if x == "true" && y == "false" then some (acc ++ "(!strict)")
    else none

/-- Whether merged IR mentions the variable `strict`. -/
def mentionsStrict (s : String) : Bool := (tokens s).contains "strict"

/-! ## Kernel checks of the lowering -/

/-- A choice that the kernel check of a function's lowering splits on. -/
inductive Choice where
  | strict | browser | annexB | calls | catchVar
  deriving BEq, Repr

def Choice.name : Choice → String
  | .strict => "strict" | .browser => "browser" | .annexB => "annexB" | .calls => "calls"
  | .catchVar => "catchVar"

/-- How the kernel check of a function's lowering covers the choices: one
kernel evaluation for each combination of the choices in `splits`, with every
other choice symbolic. -/
structure Coverage where
  /-- A declaration's name, followed for nested code by its kind and index. -/
  name : String
  splits : List Choice

/-- The check is one kernel evaluation with every choice symbolic. -/
def Coverage.symbolic (c : Coverage) : Bool := c.splits.isEmpty

/-- The checks of one function body: its IR under each strictness and
profile, and the theorems that the lowering of every function object with
this code is that IR, for every strictness, realm, option and source flag.
`cases` splits on the choices that the IR depends on; with the browser flag
the profile's other choices are irrelevant, since the lowering reads each of
them only in disjunction with it. A catch parameter's binding reads the
legacyCatchVar option in disjunction with the browser flag, and its check
splits on both. Also returns the choices the check splits on. -/
def bodyChecks (r : Realm) (t : Table) (moduleGoal : Bool) (b : Body) (psName bodyName : String) :
    Except String (Array String × List Choice) := do
  let t := {t with base := some "path", fieldName := if b.field then some "name" else none}
  let nameArg := if b.field then " (name : Key ⊕ PrivateName)" else ""
  let nameUse := if b.field then " name" else ""
  let at_ (s : Bool) (p : Profile) := outcomeText t (lowerAt r b moduleGoal s p)
  let base : Profile := ⟨false,false,false,false⟩
  let differs (f : Profile → Profile) : Except String Bool := do
    for s in [false,true] do
      for a in [false,true] do
        let p := {base with annexB := a}
        if (← at_ s p) != (← at_ s (f p)) then return true
    return false
  let splitCalls ← differs ({· with calls := true})
  let catchParam := containsCatchParameter b.body
  let splitCatch ← (do return catchParam || (← differs ({· with catchVar := true})))
  -- The leaves of the case split, browser off, with their profile.
  let mut leaves : List Profile := []
  for a in [false,true] do
    for c in (if splitCalls then [false,true] else [false]) do
      for d in (if splitCatch then [false,true] else [false]) do
        leaves := leaves ++ [⟨false,a,c,d⟩]
  let points := ⟨true,false,false,false⟩ :: leaves
  let sloppy ← points.mapM (at_ false)
  let strict ← points.mapM (at_ true)
  -- The texts at each point (the browser first), for each strictness that the
  -- check splits on.
  let branches := match (sloppy.zip strict).mapM fun (x,y) => mergeStrict x y with
    | some merged => [merged]
    | none => [sloppy,strict]
  let splitStrict := branches.length == 2
  let distinct := branches.flatten.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []
  let defName (x : String) : String :=
    match distinct.findIdx? (· == x) with
    | some 0 | none => "ir"
    | some i => s!"ir{i}"
  let strictUse (x : String) := if mentionsStrict x then " strict" else ""
  let apply (x path : String) := s!"{defName x}{nameUse}{strictUse x} {path}"
  let value (x : String) : String :=
    if x.startsWith "!" then "(.error " ++ (x.drop 1).toString ++ ")" else s!"(.ok ({apply x "path"}))"
  let mut out : Array String := #[]
  for x in distinct do
    unless x.startsWith "!" do
      let strictArg := if mentionsStrict x then " (strict : Bool)" else ""
      out := out ++ #[s!"def {defName x}{nameArg}{strictArg} (path : List Nat) : FunctionCodeData :=",
        "  " ++ x, ""]
  let uniform := distinct.length == 1 && !(distinct.headD "").startsWith "!"
  -- The outcome as a function of the split choices only, with the choices it
  -- depends on.
  let rec choose (texts : List String) (ps : List Profile) (vars : List (Choice × (Profile → Bool))) :
      String × List Choice :=
    match vars with
    | [] => match ps.head? with
      | some p => (value (texts[leaves.findIdx (· == p)]?.getD ""),[])
      | none => (value "",[])
    | (v,f) :: more =>
      let (yes,ys) := choose texts (ps.filter f) more
      let (no,ns) := choose texts (ps.filter (!f ·)) more
      if yes == no then (yes,ys) else (s!"(if {v.name} then {yes} else {no})",v :: (ys ++ ns).eraseDups)
  let vars := [(Choice.annexB,Profile.annexB)] ++ (if splitCalls then [(.calls,Profile.calls)] else []) ++
    (if splitCatch then [(.catchVar,Profile.catchVar)] else [])
  -- Each branch's outcome, and the choices its check splits on below the browser flag.
  let branch (texts : List String) : String × Bool × List Choice :=
    let web := value (texts.headD "")
    let (leaf,used) := choose texts.tail leaves vars
    let used := if catchParam && !used.contains .catchVar then used ++ [.catchVar] else used
    -- The lowering reads these choices in disjunction with the browser flag.
    if web == leaf && used.isEmpty then (web,false,used) else (s!"if browser then {web} else {leaf}",true,used)
  let outs : List (String × Bool × List Choice) := branches.map branch
  -- Where the check splits on strictness, the lowering in strict code reads
  -- the choices that sloppy code depends on as well (the legacy flags of
  -- blocks and switches test the realm and Annex B before strictness), so
  -- both branches split on the same choices.
  let browserSplit := outs.any (·.2.1)
  let usedAll := vars.map Prod.fst |>.filter fun c => outs.any (·.2.2.contains c)
  let proofOuts := if splitStrict then outs.map fun _ => (browserSplit,usedAll) else outs.map (·.2)
  let body := match outs with
    | [(a,_),(b,_)] =>
      let paren (x : String) := if x.startsWith "if " then s!"({x})" else x
      if a == b then a else s!"if strict then {paren b} else {paren a}"
    | _ => (outs.headD ("",false,[])).1
  unless uniform do
    out := out ++ #[
      "/-- The lowering's result under each strictness and each choice of the browser flag,",
      "the source's Annex B flag and the translation options. -/",
      s!"def outcome{nameArg} (strict browser annexB calls catchVar : Bool) (path : List Nat) :",
      "    Syntax.Translation FunctionCodeData :=",
      s!"  {body}", ""]
  let rhs (sv bv av cv dv : String) :=
    if uniform then s!".ok ({apply (distinct.headD "") "slots.site.path"})"
    else s!"outcome{nameUse} {sv} {bv} {av} {cv} {dv} slots.site.path"
  -- The proof of one branch: split on the browser flag, then on the choices
  -- the outcome depends on below it; a catch parameter splits on its option
  -- before the browser flag.
  let branchProof (indent : String) : Bool × List Choice → List String
    | (false,_) => [indent ++ "kernel_rfl"]
    | (true,used) =>
      if uniform then
        [indent ++ "cases catchVar <;> cases browser <;> kernel_rfl"]
      else
        [indent ++ "cases browser",
         indent ++ "· " ++ " <;> ".intercalate ((used.map (s!"cases {·.name}")) ++ ["kernel_rfl"]),
         indent ++ "· " ++ (if catchParam then "cases catchVar <;> " else "") ++ "kernel_rfl"]
  let proof := match proofOuts with
    | [x] => branchProof "  " x
    | _ => ["  cases strict"] ++ (proofOuts.map fun x => match branchProof "    " x with
        | l :: ls => ("  · " ++ (l.drop 4).toString) :: ls
        | [] => []).flatten
  let splits := (if splitStrict then [Choice.strict] else []) ++
    (if browserSplit then [.browser] else []) ++ usedAll
  out := out ++ #[
    "/-- The slots of a function object with this code. -/",
    s!"def fnSlots (slots : FunctionSlots){nameArg} (strict annexB : Bool) : FunctionSlots :=",
    "  {slots with",
    s!"    params := {psName}, code := {bodyName}, strict, asynchronous := {bool b.asynchronous},",
    s!"    fieldInitializerName := {if b.field then "some name" else "none"}, " ++
      s!"sourceFlags := ⟨{bool moduleGoal}, annexB⟩}",
    "",
    s!"theorem lowered_at (r : Realm) (slots : FunctionSlots){nameArg}",
    "    (strict browser annexB calls catchVar : Bool) :",
    "    compileFunctionData {r with browser} (fnSlots slots" ++ nameUse ++ " strict annexB) ⟨calls,catchVar⟩ =",
    s!"      {rhs "strict" "browser" "annexB" "calls" "catchVar"} := by"] ++ proof.toArray ++ #[
    "",
    "/-- The lowering for every strictness, realm, source Annex B flag and translation options. -/",
    s!"theorem lowered (r : Realm) (slots : FunctionSlots){nameArg} (strict annexB : Bool)",
    "    (opts : ScriptSyntax.Options) :",
    s!"    compileFunctionData r (fnSlots slots{nameUse} strict annexB) opts =",
    s!"      {rhs "strict" "r.browser" "annexB" "opts.legacyCallTargets" "opts.legacyCatchVar"} :=",
    s!"  lowered_at r slots{nameUse} strict r.browser annexB opts.legacyCallTargets opts.legacyCatchVar",
    "",
    "/-- The code that calls run is the denotation of the IR. -/",
    s!"theorem compiled (r : Realm) (slots : FunctionSlots){nameArg} (strict annexB : Bool)",
    "    (opts : ScriptSyntax.Options) :",
    s!"    compileFunction r (fnSlots slots{nameUse} strict annexB) opts =",
    (if uniform then s!"      .ok (({apply (distinct.headD "") "slots.site.path"}).denote r) := by"
     else s!"      ({rhs "strict" "r.browser" "annexB" "opts.legacyCallTargets" "opts.legacyCatchVar"}).map (·.denote r) := by"),
    (if uniform then "  rw [compileFunction,lowered]; rfl" else "  rw [compileFunction,lowered]"),
    ""]
  return (out,splits)

/-- An emitted module, with the coverage of the check of each function. -/
structure Emitted where
  text : String
  functions : Array Coverage

/-- A Lean module that states, for each function declaration of each file and
each function, method, class field initializer and static block nested in
it, that the data lowering of its code is the printed IR, for every
strictness, realm, translation options and source Annex B flag, and all
function slots carrying this code, proved by the kernel checking `Eq.refl`
for each choice the lowering reads. `r` is the realm used to run the lowering
natively. -/
def emitModule (r : Realm) (ns : String) (o : Options) (files : List (String × String)) :
    Except String Emitted := do
  let mut out : Array String := #[
    "import Ecma262.Semantics",
    "import Lean",
    "",
    "/-! Generated by `IR.Export.emit` (`tools/IRCheck.lean`). Do not edit.",
    "",
    "For each function declaration, and each function, method, class field initializer and",
    "static block nested in it, the kernel checks that the data lowering of its code is the",
    "printed IR, for every strictness, every realm, every translation options, every source",
    "Annex B flag and all function slots carrying this code. The IR mentions `strict` where it",
    "depends on the strictness; where it depends on the choices otherwise, `outcome` gives it as a",
    "function of them. The code the runtime executes is the denotation of this IR",
    "(`compileFunction` is `compileFunctionData` followed by `denote`). -/",
    "",
    "set_option maxRecDepth 100000",
    "set_option maxHeartbeats 0",
    "set_option linter.unusedVariables false",
    "",
    s!"namespace Checks.BodyIR.{ns}",
    "open Ecma262 Ecma262.Grammar Ecma262.Runtime",
    "",
    "open Lean Elab Tactic Meta in",
    "/-- Close `lhs = rhs` with `Eq.refl lhs`, leaving the definitional check to the kernel. -/",
    "elab \"kernel_rfl\" : tactic => do",
    "  let g ← getMainGoal",
    "  let some (ty,lhs,_) := (← instantiateMVars (← g.getType)).eq? | throwError \"not an equation\"",
    "  g.assign (mkApp2 (mkConst ``Eq.refl [← getLevel ty]) ty lhs)",
    "  replaceMainGoal []",
    "",
    "def envOf (ps : List Param) : Env := fun p => ps.contains p",
    ""]
  let mut coverage : Array Coverage := #[]
  for (label,src) in files do
    let tree ← parseScript {strict := o.strict} src
    let toks := tree.span.toArray
    out := out ++ #[s!"namespace «{label}»",
      s!"def toks : Stream := {list token toks.toList}",
      "def sp (i n : Nat) : Stream := (toks.drop i).take n",
      "def tk (i : Nat) : Token := (toks[i]?).getD ⟨[], false, []⟩", ""]
    for d in declarations tree do
      let base : Table := {toks}
      let outer : Body := ⟨"declaration",d.params,d.body,false,false⟩
      let nested := nestedBodies d.body
      -- Name the nodes that nested code shares with its IR.
      let inner := nested.flatMap (fun b => [b.params,b.body])
      let mut t := base
      let mut defs : Array String := #[]
      for (n,i) in inner.zipIdx do
        unless (t.lookup n).isSome do
          defs := defs.push s!"def n{i} : Node := {t.node n}"
          t := {t with named := t.named ++ [(n,s!"n{i}")]}
      let sourced := (functionNodes d.body) ++ (classNodes d.body) ++ (methodNodes d.body)
      t := {t with sources := sourced.map fun f =>
        (sourceText f.span,"(sourceText " ++ base.span f.span ++ ")")}
      let psNode := t.node d.params
      let bodyNode := t.node d.body
      let (checks,splits) ← (bodyChecks r t o.moduleGoal outer "psNode" "bodyNode").mapError
        (s!"{d.name}: {·}")
      coverage := coverage.push ⟨d.name,splits⟩
      out := out ++ #[s!"namespace «{d.name}»"] ++ defs ++ #[
        s!"def psNode : Node := {psNode}",
        s!"def bodyNode : Node := {bodyNode}", ""] ++ checks
      for (b,i) in nested.zipIdx do
        let some ps := t.lookup b.params | throw s!"{d.name}: unnamed parameters"
        let some bd := t.lookup b.body | throw s!"{d.name}: unnamed body"
        let (more,splits) ← (bodyChecks r t o.moduleGoal b ps bd).mapError (s!"{d.name}, {b.kind} {i}: {·}")
        coverage := coverage.push ⟨s!"{d.name}, {b.kind} {i}",splits⟩
        out := out ++ #[s!"-- The code of a nested {b.kind}.", s!"namespace «{b.kind}{i}»"] ++
          more ++ #[s!"end «{b.kind}{i}»", ""]
      out := out.push s!"end «{d.name}»" |>.push ""
    out := out.push s!"end «{label}»" |>.push ""
  out := out.push s!"end Checks.BodyIR.{ns}"
  return ⟨"\n".intercalate out.toList ++ "\n",coverage⟩

/-- The text of `emitModule`. -/
def emit (r : Realm) (ns : String) (o : Options) (files : List (String × String)) :
    Except String String :=
  (emitModule r ns o files).map (·.text)

/-! ## Entry point -/

theorem zeroAllowed (a : MathInput) : a.allowed Number.zero := MathInput.zero_allowed a

/-- The policies of a realm for running the lowering natively. The lowering
reads only the realm's browser flag and its rounding choice for decimal
literals, and the checks hold for every realm. -/
def policies : RealmLayout.Policies where
  web := ⟨false,fun _ => false⟩
  roundUp := fun _ _ => false
  localeFormatPolicy := {date := fun _ _ => JSString.empty}
  mathPolicy := ⟨fun _ _ _ => Number.zero,fun a _ _ => zeroAllowed a⟩
  power := fun b _ => b

/-- A realm for running the lowering natively. -/
def realm : Realm := RealmLayout.realm policies

/-- The kernel checks of the function declarations of a source text, and the
coverage of each function's check. The source is parsed as a Script, or as
strict code with the module goal if `moduleGoal`; the module's declarations
live in the namespace `Checks.BodyIR.ns`, the source's in `«label»` below it. -/
def checkSource (src : String) (moduleGoal := false) (ns := "Source") (label := "source") :
    Except String Emitted :=
  emitModule realm ns {strict := moduleGoal, moduleGoal} [(label,src)]

end Ecma262.Runtime.IR.Export
