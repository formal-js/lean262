module

public import Ecma262.Grammar.Contains
public import Ecma262.Grammar.Declarations
public import Ecma262.Grammar.Labels

@[expose] public section

namespace Ecma262.Grammar

/-- The optional name in a declaration is absent only for the default
export alternative. A method's ClassElementName is evaluated outside
the generator's parameters and body. -/
inductive GeneratorForm where
  | declaration (binding : Option Node)
  | expression (binding : Option Node)
  | method (key : Node)

structure GeneratorDefinition where
  form : GeneratorForm
  asynchronous : Bool
  params : Node
  body : Node

namespace GeneratorDefinition

def isMethod (g : GeneratorDefinition) : Bool :=
  match g.form with | .method _ => true | _ => false

def binding (g : GeneratorDefinition) : Option Node :=
  match g.form with
  | .declaration name | .expression name => name
  | .method _ => none

def isGenerator (tree : Node) : Bool :=
  match tree.symbol with
  | some .GeneratorDeclaration | some .GeneratorExpression | some .GeneratorMethod
  | some .AsyncGeneratorDeclaration | some .AsyncGeneratorExpression
  | some .AsyncGeneratorMethod => true
  | _ => false

/-- Extract just the nonterminal operands of an instance of the six
grammar productions. The source token stream, grammar parameters and
supplemental parses on the operands are kept intact. -/
def ofNode (tree : Node) : ModuleResult GeneratorDefinition := do
  let .production nt _ env children := tree | ModuleNames.invalid tree
  let asyncMode := nt == .AsyncGeneratorDeclaration || nt == .AsyncGeneratorExpression ||
    nt == .AsyncGeneratorMethod
  let args := children.filter (·.symbol.isSome)
  let (form,params,body) ← match nt,args with
    | .GeneratorDeclaration,[name,p,b] | .AsyncGeneratorDeclaration,[name,p,b] =>
      pure (GeneratorForm.declaration (some name),p,b)
    | .GeneratorDeclaration,[p,b] | .AsyncGeneratorDeclaration,[p,b] => do
      unless env .Default do return ← ModuleNames.invalid tree
      pure (GeneratorForm.declaration none,p,b)
    | .GeneratorExpression,[name,p,b] | .AsyncGeneratorExpression,[name,p,b] =>
      pure (GeneratorForm.expression (some name),p,b)
    | .GeneratorExpression,[p,b] | .AsyncGeneratorExpression,[p,b] =>
      pure (GeneratorForm.expression none,p,b)
    | .GeneratorMethod,[key,p,b] | .AsyncGeneratorMethod,[key,p,b] =>
      pure (GeneratorForm.method key,p,b)
    | _,_ => ModuleNames.invalid tree
  let g := GeneratorDefinition.mk form asyncMode params body
  if let some name := g.binding then
    unless name.symbol == some .BindingIdentifier do return ← ModuleNames.invalid tree
  if let .method key := form then
    unless key.symbol == some .ClassElementName do return ← ModuleNames.invalid tree
  let p := if g.isMethod then NT.UniqueFormalParameters else .FormalParameters
  let b := if asyncMode then NT.AsyncGeneratorBody else .GeneratorBody
  unless params.symbol == some p && body.symbol == some b do return ← ModuleNames.invalid tree
  return g

/-- IsSimpleParameterList on generator FormalParameters, including
UniqueFormalParameters. A trailing comma is not a parameter. -/
def simple (params : Node) : Bool :=
  params.fold fun node below =>
    match node with
    | .production .SingleNameBinding _ _ [.production .BindingIdentifier ..] => true
    | .production .FormalParameters _ _ [] => true
    | .production .FormalParameters _ _ [.production .FormalParameterList ..,.terminal _] =>
      below.headD false
    | .production .FormalParameterList _ _ [_,.terminal _,_] =>
      match below with | [xs,_,x] => xs && x | _ => false
    | .production .FormalParameters _ _ [_] | .production .FormalParameterList _ _ [_]
    | .production .FormalParameter _ _ [_] | .production .BindingElement _ _ [_]
    | .production .UniqueFormalParameters _ _ [_] => below.headD false
    | _ => false

def hasDirectSuper (g : GeneratorDefinition) : Bool :=
  containsNonterminal g.params .SuperCall || containsNonterminal g.body .SuperCall

/-- A SuperProperty can refer to the method's home object. A SuperCall
is illegal for both methods and standalone generators. -/
def validReferences (g : GeneratorDefinition) : Bool :=
  !containsNonterminal g.params .YieldExpression &&
  !(g.asynchronous && containsNonterminal g.params .AwaitExpression) &&
  !g.hasDirectSuper &&
  (g.isMethod || !(containsNonterminal g.params .SuperProperty ||
                   containsNonterminal g.body .SuperProperty))

/-- The parameter-lists early error in the pinned draft singles out
`FormalParameters : FormalParameterList`. Its non-simple check is on the
list in that production. Neither the trailing comma alternative nor the
alternative ending in FunctionRestParameter is that production. In strict
code and for UniqueFormalParameters the separate uniqueness rule applies
to the entire parameter list, including a possible rest binding. -/
def requiresUniqueParameters (strict : Bool) (params : Node) : Bool :=
  strict || params.symbol == some .UniqueFormalParameters ||
    match params with
    | .production .FormalParameters _ _ [xs@(.production .FormalParameterList ..)] =>
      !simple xs
    | _ => false

/-- The function's own directive affects both IsStrict queries. The
non-simple parameter restriction specifically requires a local directive,
whereas inherited strict mode also requires unique parameter names. -/
def valid (g : GeneratorDefinition) (outerStrict : Bool) : ModuleResult Bool := do
  let directive := hasUseStrictDirective g.body
  let strict := outerStrict || directive
  let plain := simple g.params
  if directive && !plain then return false
  if strict then
    if let some name := g.binding then
      let [id] ← boundNames name | ModuleNames.invalid name
      if id.val == [101,118,97,108] || id.val == [97,114,103,117,109,101,110,116,115] then
        return false
  let names ← boundNames g.params
  if requiresUniqueParameters strict g.params then
    unless decide names.Nodup do return false
  let lexical ← lexicallyDeclaredNames g.body
  if names.any lexical.contains then return false
  return g.validReferences

/-- The FunctionBody nested inside either kind of generator body is
a new label scope. Its hoistable declarations are var-scoped. -/
def validBody (g : GeneratorDefinition) : ModuleResult Bool := do
  let lexical ← lexicallyDeclaredNames g.body
  let vars ← varDeclaredNames g.body
  unless decide lexical.Nodup && !lexical.any vars.contains do return false
  if validLabels g.body then return true
  if StatementErrors.oversizedLabel g.body then throw .stringLimit
  return false

end GeneratorDefinition

/-- Early errors on a single declaration, expression or method, including
the parameter list and its immediately enclosed FunctionBody. The separate
identifier and statement rules still apply at their own parse nodes. -/
def validGenerator (strict : Bool) (tree : Node) : ModuleResult Bool := do
  let g ← GeneratorDefinition.ofNode tree
  unless ← g.valid strict do return false
  g.validBody

/-- Apply the generator checks to every occurrence in a refined parse,
including independent checks on nested functions skipped by Contains.
Preserve string-length failures and invalid tree diagnostics. -/
def validGenerators (origin : StrictOrigin) (tree : Node) : ModuleResult Unit :=
  forEachWithStrictness origin tree fun strict n => do
    if GeneratorDefinition.isGenerator n then
      unless ← validGenerator strict n do throw .syntaxError

/-- YieldExpression has three alternatives. The restricted production
tests the gap immediately following yield, including in the delegated
alternative where a line terminator between * and its operand is legal. -/
inductive GeneratorYield where
  | bare
  | value (operand : Node)
  | delegated (operand : Node)

def generatorYield (tree : Node) : ModuleResult GeneratorYield := do
  let .production .YieldExpression _ _ (y@(.terminal _) :: rest) := tree | ModuleNames.invalid tree
  unless y.text == [121,105,101,108,100] do return ← ModuleNames.invalid tree
  match rest with
  | [] => return .bare
  | [x@(.production .AssignmentExpression ..)] =>
    unless sameLine x.span do throw .syntaxError
    return .value x
  | [star@(.terminal _),x@(.production .AssignmentExpression ..)] =>
    unless star.text == [42] do return ← ModuleNames.invalid tree
    unless sameLine star.span do throw .syntaxError
    return .delegated x
  | _ => ModuleNames.invalid tree

end Ecma262.Grammar
