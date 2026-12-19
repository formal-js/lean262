module

public import Ecma262.Grammar.StatementErrors
public import Ecma262.Grammar.Generators
public import Ecma262.Grammar.ModuleSyntax

@[expose] public section

namespace Ecma262.Grammar.SourceCode

/-- Source membership is relative to one parse. A function is identified
by the path of its defining production, so sibling closures with identical
source text still have different code regions. -/
inductive Owner where
  | global
  | eval
  | module
  | function (site : List Nat)
  deriving DecidableEq

def outerOwner : StrictOrigin → Owner
  | .script => .global
  | .eval .. => .eval
  | .module => .module
  | .dynamicFunction _ => .function []

/-- An entire nested definition is excluded from global, eval and module
code. In enclosing function code, only the nested function's own code is
excluded. For example, a computed method name is outside the method. -/
def enter (owner : Option Owner) (node : Node) : Option Owner :=
  match owner, node.symbol with
  | some (.function _), _ => owner
  | _, some nt =>
    if Contains.ordinaryOrGenerator nt || nt == .MethodDefinition || nt == .ArrowFunction ||
        nt == .AsyncArrowFunction || nt == .ClassDeclaration || nt == .ClassExpression
    then none else owner
  | _, _ => owner

/-- Field initializers and class static block bodies also provide
[[ECMAScriptCode]], to the functions created during class evaluation.
For a parenthesized async arrow, the parameters start at ArrowFormalParameters
inside AsyncArrowHead, excluding its leading async terminal. -/
def childOwner (owner : Option Owner) (site : List Nat) (parent child : Node) : Option Owner :=
  match parent.symbol,child.symbol with
  | some .FieldDefinition,some .Initializer
  | some .ClassStaticBlock,some .ClassStaticBlockBody => some (.function site)
  | some .AsyncArrowHead,some .ArrowFormalParameters => some (.function site.dropLast)
  | some .AsyncArrowFunction,some .AsyncArrowHead => owner
  | some nt,some part =>
    if StrictMode.functionCode nt part then
      let wrapper := nt == .AsyncMethod || nt == .GeneratorMethod || nt == .AsyncGeneratorMethod
      some (.function (if wrapper then site.dropLast else site))
    else owner
  | _,_ => owner

/-- A missing owner denotes syntax outside those four regions, such as
a class's delimiters at top level. It does not imply non-strict code. -/
structure Location where
  owner : Option Owner
  strict : Bool
  deriving DecidableEq

def locateFrom (owner : Option Owner) (site : List Nat) (outer : Bool) (node : Node)
    (path : List Nat) (pending : Bool := false) : Option Location :=
  let here := enter owner node
  let mode := StrictMode.mode outer node
  match path with
  | [] => some ⟨here,mode⟩
  | i :: rest => do
    let child ← node.children[i]?
    locateFrom (childOwner here site node child) (site ++ [i])
      (mode || StrictMode.childStrict pending node child) child rest
      (if mode then false else StrictMode.pendingArrow node child)

def locate (origin : StrictOrigin) (tree : Node) (path : List Nat) : Option Location :=
  locateFrom (some (outerOwner origin)) [] (origin.initial tree) tree path

theorem locateFrom_mode (owner : Option Owner) (site : List Nat) (outer : Bool)
    (node : Node) (path : List Nat) (pending : Bool := false) :
    (locateFrom owner site outer node path pending).map Location.strict =
      StrictMode.atPath outer node path pending := by
  induction path generalizing owner site outer node pending with
  | nil => rfl
  | cons i rest ih =>
    cases h : node.children[i]? with
    | none => simp [locateFrom,StrictMode.atPath,h]
    | some child => simp [locateFrom,StrictMode.atPath,h,ih]

theorem locate_isStrict (origin : StrictOrigin) (tree : Node) (path : List Nat) :
    (locate origin tree path).map Location.strict = isStrict origin tree path :=
  locateFrom_mode _ _ _ _ _ false

/-- A direct eval inherits these facts from its actual this environment.
Indirect eval has no such context, even when the calling code is strict. -/
structure EvalContext where
  callerStrict : Bool := false
  inFunction : Bool := false
  inMethod : Bool := false
  derivedConstructor : Bool := false
  classFieldInitializer : Bool := false

inductive Entry where
  | script
  | module
  | eval (direct : Option EvalContext)

def Entry.origin : Entry → StrictOrigin
  | .script => .script
  | .module => .module
  | .eval none => .eval false false
  | .eval (some ctx) => .eval true ctx.callerStrict

def Entry.goal : Entry → NT
  | .module => .Module
  | _ => .Script

structure Features where
  annexB : Bool := false
  callTargets : Bool := false
  catchVariables : Bool := false

def Entry.config (entry : Entry) (features : Features) : Config :=
  {annexB := features.annexB, moduleGoal := entry.goal == .Module,
   strict := match entry with
     | .module => true
     | .eval (some ctx) => ctx.callerStrict
     | _ => false}

def checkScope (body : Node) : ModuleResult Unit := do
  let lexical ← lexicallyDeclaredNames body
  let variables ← varDeclaredNames body
  if !decide lexical.Nodup || lexical.any variables.contains then throw .syntaxError

def checkEvalContext (ctx : EvalContext) (tree : Node) : ModuleResult Unit := do
  if (!ctx.inFunction && containsNonterminal tree .NewTarget) ||
     (!ctx.inMethod && containsNonterminal tree .SuperProperty) ||
     (!ctx.derivedConstructor && containsNonterminal tree .SuperCall) ||
     (ctx.classFieldInitializer && containsArguments tree) then throw .syntaxError

/-- Script and module checks exclude new.target and super in their own
code. Direct eval instead uses the caller's context. Its private names
are checked later, during EvalDeclarationInstantiation. -/
def checkTopLevel (entry : Entry) (tree : Node) : ModuleResult Unit := do
  match entry, tree with
  | .script,.production .Script _ _ [] | .eval _,.production .Script _ _ []
  | .module,.production .Module _ _ [] => return ()
  | .script,.production .Script _ _ [body@(.production .ScriptBody ..)]
  | .eval _,.production .Script _ _ [body@(.production .ScriptBody ..)] =>
    checkScope body
    if let .eval context := entry then
      checkEvalContext (context.getD {}) body
      if context.isSome then return ()
    if containsSymbol body (.terminal "super") || containsNonterminal body .NewTarget ||
        !allPrivateIdentifiersValid body [] then throw .syntaxError
  | .module,.production .Module _ _ [body@(.production .ModuleBody ..)] =>
    let entries ← moduleSyntax tree
    let lexical ← lexicallyDeclaredNames body
    let variables ← varDeclaredNames body
    unless entries.validNames lexical variables do throw .syntaxError
    if containsSymbol body (.terminal "super") || containsNonterminal body .NewTarget ||
        !allPrivateIdentifiersValid body [] then throw .syntaxError
  | _,_ => ModuleNames.invalid tree

/-- IsSimpleParameterList after discharging the arrow cover. A setter
requires the same check on its one FormalParameter. -/
def simpleParameters (params : Node) : Bool :=
  match params with
  | .production .ArrowParameters _ _ [.production .BindingIdentifier ..]
  | .production .AsyncArrowBindingIdentifier _ _ [.production .BindingIdentifier ..] => true
  | .production .ArrowParameters _ _ [.production .ArrowFormalParameters _ _ [_,xs,_]]
  | .production .AsyncArrowHead _ _ [_,.production .ArrowFormalParameters _ _ [_,xs,_]]
  | .production .ArrowFormalParameters _ _ [_,xs,_]
  | .production .PropertySetParameterList _ _ [xs] => GeneratorDefinition.simple xs
  | _ => GeneratorDefinition.simple params

def parameterNode (node : Node) : Bool :=
  match node.symbol with
  | some .FormalParameters | some .UniqueFormalParameters | some .PropertySetParameterList
  | some .ArrowParameters | some .AsyncArrowBindingIdentifier | some .AsyncArrowHead => true
  | _ => false

def checkParameters (strict unique : Bool) (params body : Node) : ModuleResult Unit := do
  let directive := hasUseStrictDirective body
  if directive && !simpleParameters params then throw .syntaxError
  let names ← boundNames params
  if unique || GeneratorDefinition.requiresUniqueParameters (strict || directive) params then
    unless names.Nodup do throw .syntaxError
  if names.any (← lexicallyDeclaredNames body).contains then throw .syntaxError

def checkFunction (cfg : Config) (node : Node) : ModuleResult Unit := do
  if GeneratorDefinition.isGenerator node then
    unless ← validGenerator cfg.strict node do throw .syntaxError
    return ()
  let some nt := node.symbol | return ()
  let ordinary := Contains.ordinaryOrGenerator nt
  let arrow := nt == .ArrowFunction || nt == .AsyncArrowFunction
  let method := nt == .MethodDefinition || nt == .AsyncMethod
  unless ordinary || arrow || method do return ()
  if nt == .MethodDefinition && node.children.length == 1 then return ()
  let some body := node.children.find? (fun n => n.symbol.any StrictMode.isBody) |
    ModuleNames.invalid node
  if let some name := StatementErrors.direct node .BindingIdentifier then
    unless validIdentifier (hasUseStrictDirective body || cfg.strict) cfg.moduleGoal name do
      throw .syntaxError
  let some params := node.children.find? parameterNode | do
    -- A getter has no source-level parameter production.
    if nt == .MethodDefinition && node.children.head?.any
        (fun n => Supplemental.terminal n [103,101,116]) then return ()
    return ← ModuleNames.invalid node
  checkParameters cfg.strict (arrow || method) params body
  if nt == .ArrowFunction && containsNonterminal params .YieldExpression then throw .syntaxError
  if (nt == .ArrowFunction || nt == .AsyncFunctionDeclaration || nt == .AsyncFunctionExpression ||
      nt == .AsyncMethod) && containsNonterminal params .AwaitExpression then throw .syntaxError
  if ordinary && [params,body].any (fun n => containsNonterminal n .SuperProperty ||
      containsNonterminal n .SuperCall) then throw .syntaxError
  if nt == .AsyncMethod && classHasDirectSuper node then throw .syntaxError

/-- The check for a function or arrow is applied at its definition,
while the checks on its code run with inherited or locally introduced
strictness. All alternatives still check their own nested definitions. -/
def checkTreeMode (cfg : Config) (features : Features) (tree : Node) (json : Bool) :
    ModuleResult Unit := do
  let tree := normalizeEquivalentCovers tree
  unless fullyRefined tree do return ← ModuleNames.invalid tree
  ExpressionErrors.check cfg features.callTargets json tree
  validStatements cfg features.callTargets features.catchVariables tree
  forEachWithMode cfg.strict tree fun strict node => do
    match node.symbol with
    | some .FunctionBody => checkScope node
    | some .ClassTail => unless validClassTail node do throw .syntaxError
    | _ => checkFunction {cfg with strict} node

def checkTree (cfg : Config) (features : Features) (tree : Node) : ModuleResult Unit :=
  checkTreeMode cfg features tree false

/-- ParseJSON requests the same script checks except for the special
object initializer rule for duplicate __proto__ definitions. -/
def checkMode (entry : Entry) (features : Features) (tree : Node) (json : Bool) :
    ModuleResult Unit := do
  let cfg := {entry.config features with strict := entry.origin.initial tree}
  checkTreeMode cfg features tree json
  checkTopLevel entry tree

def check (entry : Entry) (features : Features) (tree : Node) : ModuleResult Unit :=
  checkMode entry features tree false

/-- A positive witness keeps the ASI derivation, all supplemental parses,
and regular expression acceptance together with source-level checks. -/
structure Accepted (entry : Entry) (features : Features) (source : Source) (tree : Node) : Prop where
  parsed : ASI.RefinedText (entry.config features) entry.goal [] source tree
  errors : check entry features tree = .ok ()
  patterns : ValidExpressions {entry.config features with strict := entry.origin.initial tree}
    features.callTargets false tree

/-- The four code kinds in CreateDynamicFunction. The two independent
flags select the parameter grammar, but only the ordinary body goal
takes grammar arguments directly. -/
inductive DynamicKind where
  | normal
  | generator
  | asynchronous
  | asyncGenerator
  deriving DecidableEq

namespace DynamicKind

def parameterFlags : DynamicKind → List Argument
  | .normal => [.off .Yield,.off .Await]
  | .generator => [.on .Yield,.off .Await]
  | .asynchronous => [.off .Yield,.on .Await]
  | .asyncGenerator => [.on .Yield,.on .Await]

def bodyGoal : DynamicKind → NT
  | .normal => .FunctionBody
  | .generator => .GeneratorBody
  | .asynchronous => .AsyncFunctionBody
  | .asyncGenerator => .AsyncGeneratorBody

def bodyFlags : DynamicKind → List Argument
  | .normal => [.off .Yield,.off .Await]
  | _ => []

def expressionGoal : DynamicKind → NT
  | .normal => .FunctionExpression
  | .generator => .GeneratorExpression
  | .asynchronous => .AsyncFunctionExpression
  | .asyncGenerator => .AsyncGeneratorExpression

def head (kind : DynamicKind) : Units :=
  let fn : Units := [102,117,110,99,116,105,111,110]
  let asyncHead : Units := [97,115,121,110,99,32] ++ fn
  match kind with
  | .normal => fn
  | .generator => fn ++ [42]
  | .asynchronous => asyncHead
  | .asyncGenerator => asyncHead ++ [42]

/-- UTF-16 concatenation takes place before decoding any of the three
strings. This also preserves lone surrogates in the original arguments. -/
def assemble (kind : DynamicKind) (joined bodyParse : JSString) : Units :=
  kind.head ++ [32,97,110,111,110,121,109,111,117,115,40] ++ joined.val ++
    [10,41,32,123] ++ bodyParse.val ++ [125]

end DynamicKind

/-- The inputs have already undergone HostGetCodeForEval and ToString.
Each intermediate string is subject to the ECMAScript string bound. -/
structure DynamicSource (kind : DynamicKind) (parameters : List JSString) (body : JSString) where
  joined : JSString
  bodyParse : JSString
  full : JSString
  joined_eq : joined.val = List.intercalate [44] (parameters.map Subtype.val)
  body_eq : bodyParse.val = [10] ++ body.val ++ [10]
  full_eq : full.val = kind.assemble joined bodyParse

/-- The caller's strict mode does not affect generated functions. The
body directive selects the mode for both stored fragments. The complete
expression checks binding and scope conditions across the split. -/
def dynamicConfig (features : Features) (body : Node) : Config :=
  {annexB := features.annexB, strict := hasUseStrictDirective body}

def dynamicParseConfig (features : Features) : Config := {annexB := features.annexB}

/-- The first ParseText has FormalParameters as its grammar goal. It
checks restrictions intrinsic to that fragment, even before the body
is available. The assembled expression is where the body directive affects
the parameter list and where cross-fragment errors are checked. -/
def checkParameterFragment (features : Features) (params : Node) : ModuleResult Unit := do
  checkTree (dynamicParseConfig features) features params
  if GeneratorDefinition.requiresUniqueParameters false params then
    unless (← boundNames params).Nodup do throw .syntaxError

structure DynamicAccepted {kind : DynamicKind} {parameters : List JSString} {text : JSString}
    (features : Features) (source : DynamicSource kind parameters text)
    (params body expr : Node) : Prop where
  parameterParse : ASI.RefinedText (dynamicParseConfig features) .FormalParameters
    kind.parameterFlags (UTF16.stringToCodePoints source.joined) params
  bodyParse : ASI.RefinedText (dynamicParseConfig features) kind.bodyGoal
    kind.bodyFlags (UTF16.stringToCodePoints source.bodyParse) body
  expressionParse : ASI.RefinedText (dynamicParseConfig features) kind.expressionGoal
    [] (UTF16.stringToCodePoints source.full) expr
  standaloneParametersValid : checkParameterFragment features params = .ok ()
  bodyValid : checkTree (dynamicConfig features body) features body = .ok ()
  expressionValid : checkTree (dynamicParseConfig features) features expr = .ok ()
  parametersPatterns : ValidExpressions (dynamicParseConfig features) features.callTargets false params
  bodyPatterns : ValidExpressions (dynamicConfig features body) features.callTargets false body
  expressionPatterns : ValidExpressions (dynamicParseConfig features) features.callTargets false expr
  privateNames : allPrivateIdentifiersValid expr [] = true

theorem dynamic_mode (features : Features) (body fragment : Node) :
    (dynamicConfig features body).strict = (StrictOrigin.dynamicFunction body).initial fragment :=
  rfl

end Ecma262.Grammar.SourceCode
