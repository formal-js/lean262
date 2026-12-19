import Ecma262.Grammar.Contains
import Ecma262.Grammar.ASI

namespace Checks.Contains
open Ecma262 Ecma262.Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def newWord : Token := ⟨[110,101,119],false,[]⟩
def dot : Token := ⟨[46],false,[]⟩
def target : Token := ⟨[116,97,114,103,101,116],false,[]⟩
def source := [newWord,dot,target]

def metaProperty : Parse {} .MetaProperty [] source := by
  refine Derivation.call (part := source) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := source) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact .word (t := newWord) rfl (.word (t := dot) rfl (.word (t := target) rfl .done))

theorem children_only :
    containsNonterminal (root metaProperty) .NewTarget = true ∧
    containsNonterminal (root metaProperty) .MetaProperty = false ∧
    (root metaProperty).contains .MetaProperty = true ∧
    containsSymbol (root metaProperty) (.terminal "target") = true :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem generator_barrier (ts : Stream) (env : Env) (children : List Node) (s : GrammarSymbol) :
    containsSymbol (.production .AsyncGeneratorExpression ts env children) s = false := by
  rfl

theorem static_block_barrier (ts : Stream) (env : Env) (children : List Node) (s : GrammarSymbol) :
    containsSymbol (.production .ClassStaticBlock ts env children) s = false := by
  rfl

theorem refined_formals (ts : Stream) (ρ σ : Env) (xs : List Node) (s : GrammarSymbol) :
    let formals := Node.production .ArrowFormalParameters ts σ xs
    containsSymbol (.production .ArrowParameters ts ρ [formals]) s =
      containsSymbol formals s := by
  simp [containsSymbol, Node.fold, Node.foldChildren, Grammar.Contains.foldStep,
    Grammar.Contains.search, Grammar.Contains.has, Grammar.Contains.foundAt, Node.symbol,
    Grammar.Contains.ordinaryOrGenerator]

theorem unrefined_cover (c : Config) (ts : Stream) (ρ σ : Env) (xs : List Node)
    (s : GrammarSymbol) :
    let cover := Node.production .CoverParenthesizedExpressionAndArrowParameterList ts σ xs
    let params := Node.production .ArrowParameters ts ρ [cover]
    (Refines.unchanged (c := c) (tree := params)).containsSymbol? s = none := by
  rfl

theorem resolved_refinement {c : Config} {source tree : Node} (h : Refines c source tree)
    (ready : arrowCoversResolved tree = true) (s : GrammarSymbol) :
    h.containsSymbol? s = some (containsSymbol tree s) := by
  simp [Refines.containsSymbol?, ready]

theorem strict_ancestor (tree : Node) (path : List Nat) :
    StrictMode.atPath true tree path ≠ some false := by
  induction path generalizing tree with
  | nil => simp [StrictMode.atPath, StrictMode.mode]
  | cons i rest ih =>
    cases h : tree.children[i]? with
    | none => simp [StrictMode.atPath, h]
    | some child => simpa [StrictMode.atPath, StrictMode.mode, h] using ih child

theorem strict_module (tree : Node) (path : List Nat) :
    isStrict .module tree path ≠ some false :=
  strict_ancestor tree path

/- Small production views to exercise the SDO clauses in isolation. -/
def token (word : String) : Token :=
  ⟨word.toList.map (fun c => ⟨c.toNat, by
    have h := c.valid
    unfold UInt32.isValidChar Nat.isValidChar at h
    change c.val.toNat < 1114112
    omega⟩),false,[]⟩

def lit (word : String) := Node.terminal [token word]
def name (word : String) := Node.token .IdentifierName (token word) []
def prod (nt : NT) (children : List Node) :=
  Node.production nt (children.flatMap Node.span) (fun _ => false) children

def awaitExpr := prod .UnaryExpression [
  prod .CoverAwaitExpressionAndAwaitUsingDeclarationHead [lit "await",prod .UnaryExpression []]]

theorem await_distinction :
    containsNonterminal awaitExpr .AwaitExpression = true ∧
    containsSymbol awaitExpr (.terminal "await") = true ∧
    containsNonterminal (prod .AwaitUsingDeclaration [
      prod .AwaitUsingDeclarationHead [lit "await",lit "using"],prod .BindingList [],lit ";"])
      .AwaitExpression = false := ⟨rfl,rfl,rfl⟩

def superProp := prod .SuperProperty [lit "super",lit ".",name "await"]

theorem ignore_property_names :
    containsSymbol superProp (.terminal "super") = true ∧
    containsSymbol superProp (.terminal "await") = false ∧
    containsNonterminal superProp .IdentifierName = false ∧
    containsNonterminal (prod .OptionalChain [lit "?.",name "await"]) .IdentifierName = false ∧
    containsSymbol (prod .MemberExpression [
      prod .MemberExpression [superProp],lit ".",name "this"]) (.terminal "super") = true :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def arrow := prod .ArrowFunction [
  prod .ArrowParameters [prod .ArrowFormalParameters [lit "(",prod .UniqueFormalParameters
    [prod .FormalParameters [root metaProperty]],lit ")"]],
  lit "=>",prod .ConciseBody [prod .ExpressionBody [superProp]]]

def asyncArrow := prod .AsyncArrowFunction [
  prod .AsyncArrowHead [lit "async",prod .ArrowFormalParameters [root metaProperty]],
  lit "=>",prod .AsyncConciseBody [prod .ExpressionBody [awaitExpr]]]

theorem arrow_queries :
    containsNonterminal arrow .NewTarget = true ∧
    containsNonterminal arrow .SuperProperty = true ∧
    containsSymbol arrow (.terminal "super") = true ∧
    containsNonterminal arrow .FormalParameters = false ∧
    containsNonterminal asyncArrow .NewTarget = true ∧
    containsNonterminal asyncArrow .AwaitExpression = false ∧
    containsSymbol asyncArrow (.terminal "await") = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def computedName (expr : Node) := prod .ClassElementName [
  prod .PropertyName [prod .ComputedPropertyName [lit "[",expr,lit "]"]]]

def method := prod .MethodDefinition [prod .AsyncMethod [
  lit "async",computedName awaitExpr,lit "(",prod .UniqueFormalParameters [],lit ")",lit "{",
  prod .AsyncFunctionBody [prod .FunctionBody [superProp]],lit "}"]]

def classBody := prod .ClassBody [prod .ClassElementList [
  prod .ClassElementList [prod .ClassElement [lit "static",method]],
  prod .ClassElement [prod .FieldDefinition [
    computedName (root metaProperty),prod .Initializer [lit "=",superProp]],lit ";"]]]

def classTail := prod .ClassTail [lit "{", classBody,lit "}"]

theorem class_member_visibility :
    computedPropertyContains classBody (.nt .NewTarget) = true ∧
    containsNonterminal classTail .ClassBody = true ∧
    containsNonterminal classTail .ClassHeritage = false ∧
    containsSymbol classTail (.terminal "await") = true ∧
    containsNonterminal classTail .SuperProperty = false ∧
    containsSymbol classTail (.terminal "{") = false ∧
    containsSymbol (prod .ClassTail [lit "{",lit "}"]) (.terminal "{") = true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem method_visibility :
    containsNonterminal (prod .PropertyDefinition [method]) .MethodDefinition = true ∧
    containsNonterminal (prod .PropertyDefinition [method]) .SuperProperty = false ∧
    containsNonterminal (prod .PropertyDefinition [method]) .AwaitExpression = true ∧
    containsNonterminal method .SuperProperty = true :=
  ⟨rfl,rfl,rfl,rfl⟩

def directive (word : String) :=
  prod .StatementListItem [prod .Statement [prod .ExpressionStatement [
    prod .Expression [prod .Literal [.token .StringLiteral (token word) []]],lit ";"]]]

def strictDirective := directive "'use strict'"
def strictBody := prod .FunctionBody [prod .FunctionStatementList [
  prod .StatementList [prod .StatementList [directive "\"one\""], strictDirective]]]

theorem prologue :
    hasUseStrictDirective strictBody = true ∧
    hasUseStrictDirective (prod .StatementList [prod .StatementList [
      prod .StatementListItem [prod .Declaration []]], strictDirective]) = false ∧
    hasUseStrictDirective (prod .StatementList [directive "'use\\x20strict'"]) = false :=
  ⟨rfl,rfl,rfl⟩

def prefixedString := prod .StatementListItem [prod .Statement [
  prod .ExpressionStatement [prod .Expression [prod .UnaryExpression [
    lit "!",prod .UnaryExpression [prod .Literal [.token .StringLiteral (token "'use strict'") []]]]],
    lit ";"]]]

theorem restored_prologue :
    hasUseStrictDirective (ASI.restoreSpans [false,true] strictDirective) = true ∧
    prologueCandidates (ASI.restoreSpans [false,false,true] prefixedString) = [none] ∧
    hasUseStrictDirective (ASI.restoreSpans [false,false,true,false,true]
      (prod .StatementList [prod .StatementList [prefixedString],strictDirective])) = false :=
  ⟨rfl,rfl,rfl⟩

def strictMethod := prod .MethodDefinition [computedName (root metaProperty), lit "(",
  prod .UniqueFormalParameters [],lit ")",lit "{",strictBody,lit "}"]

theorem function_code_scope :
    isStrict .script strictMethod [0] = some false ∧
    isStrict .script strictMethod [2] = some true ∧
    isStrict .script strictMethod [5] = some true ∧
    isStrict .script (prod .ClassExpression [lit "class",classTail]) [1,1] = some true ∧
    isStrict .script (prod .FunctionDeclaration [lit "function",prod .BindingIdentifier [],
      lit "(",prod .FormalParameters [],lit ")",lit "{",strictBody,lit "}"]) [1] = some true :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem origin_matters :
    isStrict (.eval true true) (prod .Script []) [] = some true ∧
    isStrict (.eval false true) (prod .Script []) [] = some false ∧
    isStrict (.dynamicFunction strictBody) (prod .FormalParameters []) [] = some true ∧
    isStrict .module (prod .Module []) [0] = none :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem strict_walk :
    allWithStrictness .script strictMethod (fun mode n =>
      (n.symbol != some .ClassElementName || !mode) &&
      (n.symbol != some .UniqueFormalParameters || mode)) = true := by rfl

end Checks.Contains
