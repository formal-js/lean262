module

public import Ecma262.Grammar.Refinement

@[expose] public section

namespace Ecma262.Grammar

/-- The only cases of Contains that ask explicitly for the covered
parse are parenthesized ArrowParameters and the three-child async arrow
alternative. `Refines.unchanged` alone need not resolve either one. -/
def arrowCoversResolved (tree : Node) : Bool :=
  tree.fold fun node below =>
    let resolved := match node with
      | .production .ArrowParameters _ _ [parameter] =>
        parameter.symbol == some .BindingIdentifier ||
        parameter.symbol == some .ArrowFormalParameters
      | .production .AsyncArrowFunction _ _ [head,_,_] =>
        head.symbol == some .AsyncArrowHead
      | _ => true
    resolved && below.all id

/-- A checked entry point when starting with the original parse. The
refinement witness ties each covered parse to the original token span,
and a missing required refinement has no Boolean answer. -/
def Refines.containsSymbol? {c : Config} {source tree : Node}
    (_ : Refines c source tree) (symbol : GrammarSymbol) : Option Bool :=
  if arrowCoversResolved tree then some (containsSymbol tree symbol) else none

def Refines.computedPropertyContains? {c : Config} {source tree : Node}
    (_ : Refines c source tree) (symbol : GrammarSymbol) : Option Bool :=
  if arrowCoversResolved tree then some (computedPropertyContains tree symbol) else none

/-- A list item is a directive candidate exactly when it is an expression
statement consisting only of a string literal and its (possibly inserted)
semicolon. Keep a barrier for every other item, including declarations. -/
def prologueCandidates (tree : Node) : List (Option Token) :=
  let visit := tree.fold (α := List (Option Token) → List (Option Token))
    fun node below => match node with
    | .production .Script .. | .production .ScriptBody ..
    | .production .Module .. | .production .ModuleBody ..
    | .production .ModuleItemList .. | .production .ModuleItem ..
    | .production .GeneratorBody .. | .production .AsyncGeneratorBody ..
    | .production .AsyncFunctionBody .. | .production .FunctionBody ..
    | .production .FunctionStatementList .. | .production .StatementList ..
    | .production .StatementListItem .. | .production .Statement .. =>
      fun tail => below.foldr (fun append rest => append rest) tail
    | .production .ConciseBody .. | .production .AsyncConciseBody .. =>
      match below with
      | [_,block,_] => block
      | _ => id
    | .production .ExpressionStatement _ _ [expr,_] =>
      -- ASI.restoreSpans removes a virtual semicolon from the enclosing
      -- statement span, but the two children are still present.
      let candidate := match expr.span with
        | [t] => if expr.contains .StringLiteral then some t else none
        | _ => none
      fun tail => candidate :: tail
    | _ => fun tail => none :: tail
  visit []

def directivePrologue (tree : Node) : List Token :=
  ((prologueCandidates tree).takeWhile Option.isSome).filterMap id

/-- Compare the original, quoted spelling, before escape decoding. -/
def isUseStrictDirective (t : Token) : Bool :=
  let text := t.text.map Fin.val
  text == "\"use strict\"".toList.map Char.toNat ||
    text == "'use strict'".toList.map Char.toNat

def hasUseStrictDirective (tree : Node) : Bool :=
  (directivePrologue tree).any isUseStrictDirective

/-- The source of the outermost parse. The dynamic constructors parse
parameters and body separately, so the body determines the mode of both. -/
inductive StrictOrigin where
  | script
  | module
  | eval (direct callerStrict : Bool)
  | dynamicFunction (body : Node)

def StrictOrigin.initial (origin : StrictOrigin) (root : Node) : Bool :=
  match origin with
  | .script => hasUseStrictDirective root
  | .module => true
  | .eval direct callerStrict => (direct && callerStrict) || hasUseStrictDirective root
  | .dynamicFunction body => hasUseStrictDirective body

namespace StrictMode

def isBody (nt : NT) : Bool :=
  match nt with
  | .FunctionBody | .GeneratorBody | .AsyncFunctionBody | .AsyncGeneratorBody
  | .ConciseBody | .AsyncConciseBody => true
  | _ => false

/-- The function name is part of function code. An object's computed
method name, in contrast, is evaluated in the surrounding code. -/
def functionCode (parent child : NT) : Bool :=
  if Contains.ordinaryOrGenerator parent then
    child == .BindingIdentifier || child == .FormalParameters || isBody child
  else match parent with
  | .MethodDefinition | .GeneratorMethod | .AsyncMethod | .AsyncGeneratorMethod =>
    child == .UniqueFormalParameters || child == .PropertySetParameterList || isBody child
  | .ArrowFunction => child == .ArrowParameters || child == .ConciseBody
  | .AsyncArrowFunction =>
    child == .AsyncArrowBindingIdentifier || child == .CoverCallExpressionAndAsyncArrowHead ||
      child == .AsyncConciseBody
  | .AsyncArrowHead => child == .ArrowFormalParameters
  | _ => false

def entersStrictFunction (parent child : Node) : Bool :=
  match parent.symbol, child.symbol with
  | some nt, some kind =>
    functionCode nt kind && parent.children.any fun n =>
      n.symbol.any isBody && hasUseStrictDirective n
  | _, _ => false

def mode (inherited : Bool) (node : Node) : Bool :=
  inherited || node.symbol == some .ClassDeclaration || node.symbol == some .ClassExpression

/-- A refined AsyncArrowHead begins with the surrounding code's
`async` terminal. Only its ArrowFormalParameters are used as the
function's [[FormalParameters]] slot. Carry the directive through
this one wrapper without changing the mode of the terminal. -/
def pendingArrow (parent child : Node) : Bool :=
  parent.symbol == some .AsyncArrowFunction && child.symbol == some .AsyncArrowHead &&
    parent.children.any fun n => n.symbol == some .AsyncConciseBody && hasUseStrictDirective n

def childStrict (pending : Bool) (parent child : Node) : Bool :=
  entersStrictFunction parent child || (pending && child.symbol == some .ArrowFormalParameters)

def atPath (inherited : Bool) (node : Node) (path : List Nat)
    (pending : Bool := false) : Option Bool :=
  let strict := mode inherited node
  match path with
  | [] => some strict
  | i :: rest => do
    let child ← node.children[i]?
    atPath (strict || childStrict pending node child) child rest
      (if strict then false else pendingArrow node child)

end StrictMode

/-- IsStrict for a parse node identified by its occurrence within the
outer parse. Child indices are zero-based and count terminal nodes.
An invalid path has no corresponding Parse Node. -/
def isStrict (origin : StrictOrigin) (root : Node) (path : List Nat) : Option Bool :=
  StrictMode.atPath (origin.initial root) root path

/-- Visit in source order, entering an enclosing node before its children.
The mode propagation is the same as for an individual `isStrict` query. -/
def forEachWithMode {ε : Type} (inherited : Bool) (root : Node)
    (check : Bool → Node → Except ε Unit) : Except ε Unit :=
  let visit := root.fold (α := Bool → Bool → Except ε Unit) fun node below outer pending => do
    let strict := StrictMode.mode outer node
    check strict node
    for (child, walk) in node.children.zip below do
      walk (strict || StrictMode.childStrict pending node child)
        (if strict then false else StrictMode.pendingArrow node child)
  visit inherited false

def forEachWithStrictness {ε : Type} (origin : StrictOrigin) (root : Node)
    (check : Bool → Node → Except ε Unit) : Except ε Unit :=
  forEachWithMode (origin.initial root) root check

def allWithMode (inherited : Bool) (root : Node) (check : Bool → Node → Bool) : Bool :=
  let result := forEachWithMode inherited root (ε := Unit) fun strict node =>
    if check strict node then .ok () else .error ()
  result.toOption.isSome

def allWithStrictness (origin : StrictOrigin) (root : Node) (check : Bool → Node → Bool) : Bool :=
  allWithMode (origin.initial root) root check

theorem StrictMode.any_filter_symbol (ns : List Node) :
    ns.any (fun n => n.symbol.any StrictMode.isBody && hasUseStrictDirective n) =
    (ns.filter (·.symbol.isSome)).any
      (fun n => n.symbol.any StrictMode.isBody && hasUseStrictDirective n) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    cases tag : n.symbol <;> simp [tag,ih]

end Ecma262.Grammar
