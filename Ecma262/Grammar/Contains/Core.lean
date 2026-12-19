module

public import Ecma262.Grammar.Tree

@[expose] public section

namespace Ecma262.Grammar

/-- A named grammar symbol, or a literal terminal in source code points.
Use `spelling` directly for code points outside Lean's Unicode scalar type. -/
inductive GrammarSymbol where
  | nt (name : NT)
  | spelling (text : List Nat)
  deriving DecidableEq

def GrammarSymbol.terminal (word : String) : GrammarSymbol :=
  .spelling (word.toList.map Char.toNat)

namespace Contains

/-- Token nodes are the named terminals of the syntactic grammar.
The lexical derivation stored under a token is a separate parse. -/
def instanceOf (node : Node) (symbol : GrammarSymbol) : Bool :=
  match symbol, node with
  | .nt name, _ => node.symbol == some name
  | .spelling text, .terminal _ => node.text == text
  | _, _ => false

def arrowSymbol (s : GrammarSymbol) : Bool :=
  s == .nt .NewTarget || s == .nt .SuperProperty || s == .nt .SuperCall ||
  s == .terminal "super" || s == .terminal "this"

def ordinaryOrGenerator (nt : NT) : Bool :=
  match nt with
  | .FunctionDeclaration | .FunctionExpression | .GeneratorDeclaration | .GeneratorExpression
  | .AsyncFunctionDeclaration | .AsyncFunctionExpression
  | .AsyncGeneratorDeclaration | .AsyncGeneratorExpression => true
  | _ => false

/-- The supplemental syntax for the unary alternative changes only the
production name. The same cover in an await-using declaration is not
an AwaitExpression. -/
theorem unaryCoverRules (c : Config) :
    productions c .CoverAwaitExpressionAndAwaitUsingDeclarationHead =
    productions c .AwaitExpression := rfl

/-- Reuse the complete derivation, including the UnaryExpression
operand, under the supplemental grammar's goal symbol. -/
def coveredAwaitExpression
    (cover : Parse c .CoverAwaitExpressionAndAwaitUsingDeclarationHead args tokens) :
    Parse c .AwaitExpression args tokens :=
  match cover with
  | .call rule enabled sub check next => .call rule enabled sub check next

theorem coveredAwaitChildren
    (cover : Parse c .CoverAwaitExpressionAndAwaitUsingDeclarationHead args tokens) :
    (root (coveredAwaitExpression cover)).children = (root cover).children := by
  cases cover with
  | call _ _ _ _ next => cases next; rfl

/-- Both SDOs are evaluated in a single structural fold. The computed
component is used only on the domain of ComputedPropertyContains. -/
structure Result where
  found : Bool
  computed : Bool

abbrev Children := List (Node × Result)

def foundAt (xs : Children) (nt : NT) : Bool :=
  xs.any fun (n,r) => n.symbol == some nt && r.found

def computedAt (xs : Children) (nt : NT) : Bool :=
  xs.any fun (n,r) => n.symbol == some nt && r.computed

def has (xs : Children) (nt : NT) : Bool :=
  xs.any fun (n,_) => n.symbol == some nt

def computed (nt : NT) (xs : Children) : Bool :=
  match nt with
  | .PropertyName => foundAt xs .ComputedPropertyName
  | .ClassElementName => computedAt xs .PropertyName
  | .MethodDefinition =>
    computedAt xs .ClassElementName || computedAt xs .GeneratorMethod ||
    computedAt xs .AsyncGeneratorMethod || computedAt xs .AsyncMethod
  | .GeneratorMethod | .AsyncGeneratorMethod | .AsyncMethod | .FieldDefinition =>
    computedAt xs .ClassElementName
  | .ClassElement => computedAt xs .MethodDefinition || computedAt xs .FieldDefinition
  | .ClassElementList => computedAt xs .ClassElementList || computedAt xs .ClassElement
  | .ClassBody => computedAt xs .ClassElementList
  | _ => false

def search (s : GrammarSymbol) (nt : NT) (xs : Children) : Bool := Id.run do
  if ordinaryOrGenerator nt || nt == .ClassStaticBlock then return false
  match nt with
  | .ClassTail =>
    -- With *no* ClassBody the default algorithm applies (including braces).
    if has xs .ClassBody then
      if s == .nt .ClassBody then return true
      if s == .nt .ClassHeritage then return has xs .ClassHeritage
      return foundAt xs .ClassHeritage || computedAt xs .ClassBody
  | .ArrowFunction =>
    return arrowSymbol s && (foundAt xs .ArrowParameters || foundAt xs .ConciseBody)
  | .ArrowParameters =>
    -- Refines.arrow puts the covered ArrowFormalParameters directly here.
    if has xs .ArrowFormalParameters then return foundAt xs .ArrowFormalParameters
  | .AsyncArrowFunction =>
    -- The single-identifier alternative tests only the body.
    return arrowSymbol s && (foundAt xs .AsyncArrowHead || foundAt xs .AsyncConciseBody)
  | .PropertyDefinition =>
    if has xs .MethodDefinition then
      return s == .nt .MethodDefinition || computedAt xs .MethodDefinition
  | .LiteralPropertyName =>
    if has xs .IdentifierName then return false
  | .MemberExpression | .CallExpression | .OptionalChain =>
    if has xs .IdentifierName then return foundAt xs nt
  | .SuperProperty =>
    if has xs .IdentifierName then return s == .terminal "super"
  | .UnaryExpression =>
    if s == .nt .AwaitExpression && has xs .CoverAwaitExpressionAndAwaitUsingDeclarationHead then
      return true
  | _ => pure ()
  return xs.any fun (child,r) => instanceOf child s || r.found

def foldStep (s : GrammarSymbol) (node : Node) (below : List Result) : Result :=
  match node with
  | .production nt _ _ nodes =>
    let xs := nodes.zip below
    ⟨search s nt xs, computed nt xs⟩
  | .terminal _ | .token .. => ⟨false,false⟩

end Contains

/-- Static Semantics: Contains. Query the children, excluding the root,
after supplemental arrow parses have been supplied by `Refines`.
`Node.contains` instead tests raw structural membership. -/
def containsSymbol (tree : Node) (symbol : GrammarSymbol) : Bool :=
  (tree.fold (Contains.foldStep symbol)).found

def containsNonterminal (tree : Node) (nt : NT) : Bool :=
  containsSymbol tree (.nt nt)

/-- Static Semantics: ComputedPropertyContains, including the implied
chain productions (ClassBody, ClassElement, MethodDefinition, etc.). -/
def computedPropertyContains (tree : Node) (symbol : GrammarSymbol) : Bool :=
  (tree.fold (Contains.foldStep symbol)).computed

/-- §15.9.1 queries the original call cover at the enclosing async arrow.
The new AsyncArrowHead can have different Yield and Await parameters. -/
def validAsyncCover (cover : Node) : Bool :=
  !(containsNonterminal cover .YieldExpression || containsNonterminal cover .AwaitExpression)

end Ecma262.Grammar
