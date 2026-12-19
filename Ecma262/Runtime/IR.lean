module

public import Ecma262.Runtime.LiteralTypes
public import Ecma262.Runtime.DynamicImport
public import Ecma262.Runtime.Yield
public import Ecma262.Runtime.Async
public import Ecma262.Runtime.FunctionCreate
public import Ecma262.Runtime.GeneratorCreate
public import Ecma262.Runtime.LiteralBounds
public import Ecma262.Runtime.LiteralObjects.Evaluation
public import Ecma262.Runtime.ClassDefinition
public import Ecma262.Runtime.Destructuring.Evaluation

@[expose] public section

namespace Ecma262.Runtime
namespace Syntax

/-- AssignmentTargetType of an expression, with the web-compatible call
targets of Annex B kept apart from invalid ones. -/
inductive Target where | simple | webCompat | invalid
  deriving DecidableEq

end Syntax

deriving instance DecidableEq for ComparisonOp
deriving instance DecidableEq for Logical
deriving instance DecidableEq for Unary

/-!
# Expression IR

The lowering of expressions produces this data. Each constructor of `Code`
corresponds to one combinator of the evaluation semantics, and `Code.denote`
maps it to exactly the closure that the combinator builds. The evaluation of
a lowered expression is therefore `denote` of its data by definition.

Realm and Config are parameters of the lowering. Choices that depend on them
at lowering time (strictness, the module goal, web compatibility) are fixed in
the data. The realm needed at run time is the argument of `denote`.

Every expression lowers to data: there are no closure leaves. Function,
arrow and generator expressions, template literals, regular expression
literals and class elements share their parse nodes with the source tree.

## Nested function code

A nested function definition (`Code.function`, `arrow`, `generator`, an
object literal or class method, a hoisted `FunctionDecl`) keeps its
parameter and body *nodes* in an `OrdinaryFunctionSyntax`, and a class field
or static block keeps its Initializer or body node. Their code is not
lowered with the enclosing code. This is the specification's structure:
OrdinaryFunctionCreate stores the parse nodes in the function object, and
the code of a function is evaluated, here lowered by `compileFunction`, when
it is called. It also keeps the lowering of a body linear in its size and
leaves a nested function that is never called unlowered.

A checker obtains the IR of nested code the same way the runtime does: by
`compileFunctionData` of slots carrying its nodes. The function object
created from an `OrdinaryFunctionSyntax` `f` has `params := f.params`,
`code := f.body`, `strict := f.strict`, `asynchronous := f.asynchronous`,
`sourceFlags := f.sourceFlags` and site path `f.path` (see
`ordinaryFunctionCreate`), and `compileFunctionData_congr` states that the
lowering reads nothing else of the slots besides the field name of a field
initializer. `IR.Export` emits the kernel checks of the nested code of each
exported function in this form.

Parse nodes carry their grammar environments as functions, so these types
have no derived decidable equality; the exporter compares nodes by
`IR.Export.sameNode`.
-/
namespace IR

mutual
/-- An expression evaluation. Each constructor is one combinator. -/
inductive Code : Type 1 where
  /-- A literal with its value. -/
  | literal (v : Value)
  /-- A DecimalLiteral with the digits of its source text. Rounding a value
  with more than 20 significant digits is a choice of the realm, so the
  Number is obtained in `denote`. -/
  | decimal (digits : List Nat)
  /-- A string literal whose SV exceeds the String bound. -/
  | missingString
  /-- An IdentifierReference with its StringValue. -/
  | identifier (name : JSString) (strict : Bool)
  /-- An IdentifierReference whose StringValue exceeds the String bound. -/
  | oversizedIdentifier
  | this
  | newTarget
  | importMeta
  | importCall (specifier : Code)
  | importCallWith (specifier options : Code)
  | conditional (test yes no : Code)
  | comma (lhs rhs : Code)
  | binary (lhs : Code) (op : BinaryOp) (rhs : Code)
  | compare (lhs : Code) (op : ComparisonOp) (rhs : Code)
  | logical (lhs : Code) (op : Logical) (rhs : Code)
  | privateIn (name : JSString) (rhs : Code)
  | assign (lhs : Code) (webCompat : Bool) (name : Option JSString) (rhs : Code)
  | logicalAssign (lhs : Code) (name : Option JSString) (op : Logical) (rhs : Code)
  | compoundAssign (lhs : Code) (webCompat : Bool) (op : BinaryOp) (rhs : Code)
  | update (target : Code) (webCompat increment postfixForm : Bool)
  | unary (op : Unary) (operand : Code)
  /-- `new` without Arguments. -/
  | newBare (callee : Code)
  | new (callee : Code) (args : List Arg)
  | superCall (args : List Arg)
  | call (callee : Code) (args : List Arg) (strict tail : Bool)
  | expressionKey (base key : Code) (strict : Bool)
  | identifierKey (base : Code) (name : JSString) (strict : Bool)
  /-- Property access by an IdentifierName beyond the String bound. -/
  | unavailableKey (base : Code) (strict : Bool)
  | privateKey (base : Code) (name : JSString)
  | superExpressionKey (key : Code) (strict : Bool)
  | superIdentifierKey (name : JSString) (strict : Bool)
  | superUnavailableKey (strict : Bool)
  | optionalChain (base : Code) (first : Step) (rest : List Step)
  | yield (operand : Code) (delegate : Bool)
  | yieldEmpty
  | await (operand : Code)
  /-- A FunctionExpression or AsyncFunctionExpression, with its optional
  BindingIdentifier. -/
  | function (spec : OrdinaryFunctionSyntax) (binding : Option JSString)
  /-- An ArrowFunction or AsyncArrowFunction. -/
  | arrow (spec : OrdinaryFunctionSyntax)
  /-- A GeneratorExpression or AsyncGeneratorExpression. -/
  | generator (spec : OrdinaryFunctionSyntax) (binding : Option JSString)
  /-- A RegularExpressionLiteral. -/
  | regExp (literal : Grammar.Node)
  /-- An untagged TemplateLiteral with its substitutions. -/
  | template (literal : Grammar.Node) (substitutions : List Code)
  /-- A tagged template. The site is the template's syntax path. -/
  | taggedTemplate (tag : Code) (path : List Nat) (literal : Grammar.Node)
      (substitutions : List Code) (tail : Bool)
  /-- An ArrayLiteral with its elements. -/
  | array (items : List Element)
  /-- An ObjectLiteral with its property definitions. `json` selects the
  evaluation of JSON text by JSON.parse, in which `__proto__` defines an own
  property; the lowering of source code always sets it to false. -/
  | object (items : List Property) (json : Bool)
  /-- A destructuring assignment `pattern = rhs`. -/
  | destructure (pattern : Pattern) (rhs : Code)
  /-- A ClassExpression, with the parts of its ClassSyntax and its optional
  BindingIdentifier. -/
  | «class» (source : Grammar.Source) (heritage : Option Code) (elements : List ClassElement)
      (sourceFlags : SourceFlags) (binding : Option JSString)

inductive Arg : Type 1 where
  | single (x : Code)
  | spread (x : Code)

/-- One step of an OptionalChain. -/
inductive Step : Type 1 where
  | call (args : List Arg) (tail : Bool)
  | computed (key : Code) (strict : Bool)
  | named (name : JSString) (strict : Bool)
  | unavailableName (strict : Bool)
  | privateName (name : JSString)

/-- An element of an ArrayLiteral. -/
inductive Element : Type 1 where
  | elision (width : Nat)
  | single (x : Code)
  | spread (x : Code)

/-- A PropertyName, or the name of a class element or a destructuring
property. -/
inductive PropName : Type 1 where
  /-- An IdentifierName or StringLiteral, with its StringValue. -/
  | text (s : JSString)
  /-- A name whose StringValue exceeds the String bound. -/
  | unavailable
  /-- A NumericLiteral with its value; the name is its ToString. -/
  | numeric (v : Value)
  /-- A DecimalLiteral with its digits. Its value, and so its ToString,
  rounds with the realm's choice, as for `Code.decimal`. -/
  | decimal (digits : List Nat)
  /-- A ComputedPropertyName. -/
  | computed (x : Code)

/-- A PropertyDefinition of an ObjectLiteral. -/
inductive Property : Type 1 where
  /-- An IdentifierReference shorthand, with its StringValue. -/
  | shorthand (name : JSString) (x : Code)
  /-- An IdentifierReference shorthand whose StringValue exceeds the String
  bound. -/
  | oversizedShorthand (name : OversizedName)
  | pair (name : PropName) (x : Code)
  | spread (x : Code)
  | method (tree : OrdinaryFunctionSyntax) (name : PropName) (kind : MethodKind)
  | generatorMethod (tree : OrdinaryFunctionSyntax) (name : PropName)

/-- A ClassElementName. -/
inductive MethodKey : Type 1 where
  | property (name : PropName)
  | privateIdentifier (description : JSString)

/-- The member of a ClassElement, or a method of an ObjectLiteral before it
is placed. A field keeps its Initializer node and a static block its body;
their code is lowered when the synthetic function is called. -/
inductive Member : Type 1 where
  | method (tree : OrdinaryFunctionSyntax) (name : MethodKey) (kind : MethodKind)
  | generatorMethod (tree : OrdinaryFunctionSyntax) (name : MethodKey)
  | field (name : MethodKey) (initializer : Option Grammar.Node) (path : List Nat)
  | block (body : Grammar.Node) (path : List Nat)
  | empty

/-- A ClassElement with its parse node, which the static semantics of the
class definition read. -/
inductive ClassElement : Type 1 where
  | mk (node : Grammar.Node) (member : Member)

/-- An ObjectBindingPattern, ArrayBindingPattern, ObjectAssignmentPattern or
ArrayAssignmentPattern. Whether it binds or assigns is decided by where it
occurs: as a `Target.binding`, a binding, a parameter or a catch or for
declaration it initializes bindings; as a `Target.assignment` or a
destructuring assignment it assigns. -/
inductive Pattern : Type 1 where
  | object (strict : Bool) (items : List PatProperty) (rest : Option Target)
  | array (strict : Bool) (items : List PatEntry) (trailing : Nat) (rest : Option Target)

/-- The target of a pattern element. -/
inductive Target : Type 1 where
  /-- A BindingIdentifier. -/
  | bindingName (name : JSString)
  /-- A nested BindingPattern. -/
  | binding (p : Pattern)
  /-- A simple DestructuringAssignmentTarget, with the name NamedEvaluation
  of a default receives (its IdentifierReference, if it is one). -/
  | expression (x : Code) (assignedName : Option JSString)
  /-- A nested AssignmentPattern. -/
  | assignment (p : Pattern)

/-- A BindingElement or AssignmentElement with its optional Initializer. -/
inductive PatElement : Type 1 where
  | mk (target : Target) (init : Option Code)

/-- A BindingProperty or AssignmentProperty. -/
inductive PatProperty : Type 1 where
  | mk (name : PropName) (element : PatElement)

/-- An element of an array pattern after `holes` elisions. -/
inductive PatEntry : Type 1 where
  | mk (holes : Nat) (element : PatElement)
end

def PatElement.target : PatElement → Target
  | .mk t _ => t

def PatElement.init : PatElement → Option Code
  | .mk _ init => init

def PatProperty.name : PatProperty → PropName
  | .mk name _ => name

def PatProperty.element : PatProperty → PatElement
  | .mk _ e => e

def PatEntry.holes : PatEntry → Nat
  | .mk holes _ => holes

def PatEntry.element : PatEntry → PatElement
  | .mk _ e => e

/-- A PropName is computed exactly when it is a ComputedPropertyName. -/
def PropName.isComputed : PropName → Bool
  | .computed _ => true
  | _ => false

mutual
/-- BoundNames of a binding pattern. -/
def Pattern.names : Pattern → List JSString
  | .object _ items rest => PatProperty.namesAll items ++ Target.namesOpt rest
  | .array _ items _ rest => PatEntry.namesAll items ++ Target.namesOpt rest

def Target.names : Target → List JSString
  | .bindingName n => [n]
  | .binding p => p.names
  | _ => []

def Target.namesOpt : Option Target → List JSString
  | none => []
  | some t => t.names

def PatElement.names : PatElement → List JSString
  | .mk t _ => t.names

def PatProperty.namesAll : List PatProperty → List JSString
  | [] => []
  | .mk _ e :: ps => e.names ++ PatProperty.namesAll ps

def PatEntry.namesAll : List PatEntry → List JSString
  | [] => []
  | .mk _ e :: es => e.names ++ PatEntry.namesAll es
end

mutual
/-- ContainsExpression of a binding pattern. -/
def Pattern.containsExpression : Pattern → Bool
  | .object _ items _ => PatProperty.containsAny items
  | .array _ items _ rest => PatEntry.containsAny items || Target.containsOpt rest

def Target.containsExpression : Target → Bool
  | .binding p => p.containsExpression
  | _ => false

def Target.containsOpt : Option Target → Bool
  | none => false
  | some t => t.containsExpression

def PatElement.containsExpression : PatElement → Bool
  | .mk t init => init.isSome || t.containsExpression

def PatProperty.containsAny : List PatProperty → Bool
  | [] => false
  | .mk name e :: ps => (name.isComputed || e.containsExpression) || PatProperty.containsAny ps

def PatEntry.containsAny : List PatEntry → Bool
  | [] => false
  | .mk _ e :: es => e.containsExpression || PatEntry.containsAny es
end

section
variable {ps : List PatProperty} {es : List PatEntry}

theorem PatProperty.namesAll_eq (ps : List PatProperty) :
    PatProperty.namesAll ps = ps.flatMap fun p => p.element.target.names := by
  induction ps with
  | nil => rfl
  | cons p _ ih => cases p with | mk _ e => cases e; simp [PatProperty.namesAll,ih,PatElement.names,
      PatProperty.element,PatElement.target]

theorem PatEntry.namesAll_eq (es : List PatEntry) :
    PatEntry.namesAll es = es.flatMap fun p => p.element.target.names := by
  induction es with
  | nil => rfl
  | cons p _ ih => cases p with | mk _ e => cases e; simp [PatEntry.namesAll,ih,PatElement.names,
      PatEntry.element,PatElement.target]

theorem Target.namesOpt_eq (t : Option Target) : Target.namesOpt t = t.toList.flatMap Target.names := by
  cases t <;> simp [Target.namesOpt]

theorem PatElement.containsExpression_eq (e : PatElement) :
    e.containsExpression = (e.init.isSome || e.target.containsExpression) := by
  cases e; rfl

theorem PatProperty.containsAny_eq (ps : List PatProperty) :
    PatProperty.containsAny ps = ps.any fun p => p.name.isComputed || p.element.containsExpression := by
  induction ps with
  | nil => rfl
  | cons p _ ih => cases p; simp [PatProperty.containsAny,ih,PatProperty.name,PatProperty.element]

theorem PatEntry.containsAny_eq (es : List PatEntry) :
    PatEntry.containsAny es = es.any fun p => p.element.containsExpression := by
  induction es with
  | nil => rfl
  | cons p _ ih => cases p; simp [PatEntry.containsAny,ih,PatEntry.element]

theorem Target.containsOpt_eq (t : Option Target) :
    Target.containsOpt t = t.any Target.containsExpression := by
  cases t <;> rfl
end

/-- IsAnonymousFunctionDefinition: a function, arrow, generator or class
definition without a BindingIdentifier. -/
def Code.anonymousFunction : Code → Bool
  | .function _ binding | .generator _ binding | .class _ _ _ _ binding => binding.isNone
  | .arrow _ => true
  | _ => false

/-- The right-hand side of an assignment, with NamedEvaluation if the
expression is an anonymous function definition. -/
def rhsOf (named : Option ((Key ⊕ PrivateName) → Program Value)) (eval : Evaluation) :
    AssignmentRhs :=
  match named with
  | some make => .anonymous eval (fun s => make (.inl (.str s)))
  | none => .expression eval

mutual
/-- NamedEvaluation of an anonymous function or class definition. -/
def Code.named (r : Realm) : Code → Option ((Key ⊕ PrivateName) → Program Value)
  | .function spec binding => if binding.isSome then none else
    some (fun name => instantiateOrdinaryFunctionExpression spec binding (some name))
  | .arrow spec => some (fun name => instantiateArrowFunctionExpression spec (some name))
  | .generator spec binding => if binding.isSome then none else
    some (fun name => instantiateGeneratorFunctionExpression spec binding (some name))
  | .class source heritage elements flags binding => if binding.isSome then none else
    some (fun name => classExpressionEvaluation
      ⟨source,Code.denoteOpt r heritage,ClassElement.denoteAll r elements,flags⟩ none (some name))
  | _ => none

def Code.denote (r : Realm) : Code → Evaluation
  | .literal v => do return .value (← (.done v : Program Value))
  | .decimal ds =>
    match NumericText.decimalNumber r.options.roundUp ds with
    | some n => do return .value (← (.done (.number n) : Program Value))
    | none => required none
  | .missingString => do return .value (← (required none : Program Value))
  | .identifier s strict => do return .ref (← resolveBinding s strict)
  | .oversizedIdentifier => required none
  | .this => do return .value (← resolveThisBinding)
  | .newTarget => do return .value (← getNewTarget)
  | .importMeta => do return .value (← evaluateImportMeta r)
  | .importCall x => do return .value (← evaluateImportCall r (x.denote r))
  | .importCallWith x opts =>
    do return .value (← evaluateImportCall r (x.denote r) (some (opts.denote r)))
  | .conditional x y z =>
    do return .value (← conditional r (x.denote r) (y.denote r) (z.denote r))
  | .comma x y => do return .value (← comma r (x.denote r) (y.denote r))
  | .binary x op y => do return .value (← binaryExpression r (x.denote r) op (y.denote r))
  | .compare x op y =>
    do return .value (← (do return .boolean (← compareExpression r (x.denote r) op (y.denote r)) :
      Program Value))
  | .logical x op y => do return .value (← logicalExpression r (x.denote r) op (y.denote r))
  | .privateIn name y =>
    do return .value (← (do return .boolean (← privateIn r name (y.denote r)) : Program Value))
  | .assign x compat name y =>
    do return .value (← assign r (x.denote r) compat name (rhsOf (y.named r) (y.denote r)))
  | .logicalAssign x name op y =>
    do return .value (← logicalAssign r (x.denote r) name op (rhsOf (y.named r) (y.denote r)))
  | .compoundAssign x compat op y =>
    do return .value (← compoundAssign r (x.denote r) compat op (y.denote r))
  | .update x compat increment postfixForm =>
    do return .value (← update r (x.denote r) compat increment postfixForm)
  | .unary op x => do return .value (← unary r op (x.denote r))
  | .newBare x => do return .value (← evaluateNew r (x.denote r) (pure []))
  | .new x args =>
    do return .value (← evaluateNew r (x.denote r) (argumentListEvaluation r (Arg.denoteAll r args)))
  | .superCall args =>
    do return .value (← superCall r (argumentListEvaluation r (Arg.denoteAll r args)))
  | .call x args strict tail => do
    let (fn,source) ← readOperand r (← x.denote r)
    if let .ref ⟨.binding _ name,_⟩ := source then
      if name == lit "eval" && fn == .object r.evalFunction then
        let arg :: _ ← argumentListEvaluation r (Arg.denoteAll r args) | return .value .undefined
        return .value (← Program.issue (.directEval r arg strict))
    return .value (← evaluateCall fn source (argumentListEvaluation r (Arg.denoteAll r args)) tail)
  | .expressionKey x key strict =>
    do return .ref (← (do evaluatePropertyAccessWithExpressionKey r (← evalValue r (x.denote r))
                            (key.denote r) strict : Program Reference))
  | .identifierKey x s strict =>
    do return .ref (← (do return evaluatePropertyAccessWithIdentifierKey
                            (← evalValue r (x.denote r)) s strict : Program Reference))
  | .unavailableKey x strict =>
    do return .ref (← (do unavailableProperty (← evalValue r (x.denote r)) strict : Program Reference))
  | .privateKey x s =>
    do return .ref (← (do makePrivateReference (← evalValue r (x.denote r)) s : Program Reference))
  | .superExpressionKey key strict => do return .ref (← superProperty r (key.denote r) strict)
  | .superIdentifierKey s strict =>
    do return .ref (← superProperty r (.done (.value (.string s))) strict)
  | .superUnavailableKey strict =>
    do return .ref (← (do
      let actualThis ← resolveThisBinding
      makeSuperPropertyReference actualThis (.string (← required none)) strict : Program Reference))
  | .optionalChain x first rest =>
    optionalChain r (x.denote r) (first.denote r) (Step.denoteAll r rest)
  | .yield x delegate => do return .value (← evaluateYield r (some (x.denote r)) delegate)
  | .yieldEmpty => do return .value (← evaluateYield r none false)
  | .await x => do return .value (← (do await r (← evalValue r (x.denote r)) : Program Value))
  | .function spec binding => do return .value (← instantiateOrdinaryFunctionExpression spec binding none)
  | .arrow spec => do return .value (← instantiateArrowFunctionExpression spec)
  | .generator spec binding =>
    do return .value (← instantiateGeneratorFunctionExpression spec binding none)
  | .regExp literal => do return .value (← LiteralBounds.regExpEvaluation r literal)
  | .template literal subs => LiteralBounds.templateEvaluation r literal (Code.denoteAll r subs)
  | .taggedTemplate tag path literal subs tail => do
    let site := TemplateSite.mk (← currentContext).templateRoot path
    LiteralBounds.taggedTemplate r (tag.denote r) site literal (Code.denoteAll r subs) tail
  | .array items => do return .value (← LiteralObjects.arrayLiteral r (Element.denoteAll r items))
  | .object items json =>
    do return .value (← LiteralObjects.objectLiteral r (Property.denoteAll r items) json)
  | .destructure p rhs =>
    Destructuring.assignmentEvaluation r ⟨fun v => p.denote r v none⟩ (rhs.denote r)
  | .class source heritage elements flags binding =>
    do return .value (← classExpressionEvaluation
      ⟨source,Code.denoteOpt r heritage,ClassElement.denoteAll r elements,flags⟩ binding)

def Code.denoteAll (r : Realm) : List Code → List Evaluation
  | [] => []
  | x :: xs => x.denote r :: Code.denoteAll r xs

def Code.denoteOpt (r : Realm) : Option Code → Option Evaluation
  | none => none
  | some x => some (x.denote r)

def Arg.denote (r : Realm) : Arg → ArgumentItem
  | .single x => .single (x.denote r)
  | .spread x => .spread (x.denote r)

def Arg.denoteAll (r : Realm) : List Arg → List ArgumentItem
  | [] => []
  | a :: as => a.denote r :: Arg.denoteAll r as

def Step.denote (r : Realm) : Step → ChainStep
  | .call args tail => .call (argumentListEvaluation r (Arg.denoteAll r args)) tail
  | .computed x strict => .computed (x.denote r) strict
  | .named s strict => .named s strict
  | .unavailableName strict => .unavailableName strict
  | .privateName s => .privateName s

def Step.denoteAll (r : Realm) : List Step → List ChainStep
  | [] => []
  | s :: ss => s.denote r :: Step.denoteAll r ss

def Element.denote (r : Realm) : Element → LiteralElement
  | .elision n => .elision n
  | .single x => .single (x.denote r)
  | .spread x => .spread (x.denote r)

def Element.denoteAll (r : Realm) : List Element → List LiteralElement
  | [] => []
  | e :: es => e.denote r :: Element.denoteAll r es

def PropName.denote (r : Realm) : PropName → LiteralName
  | .text s => LiteralObjects.textName s
  | .unavailable => LiteralObjects.unavailableName
  | .numeric v => LiteralObjects.numericName r v
  | .decimal ds => match NumericText.decimalNumber r.options.roundUp ds with
    | some n => LiteralObjects.numericName r (.number n)
    | none => LiteralObjects.unavailableName
  | .computed x => LiteralObjects.computedName r (x.denote r)

def Property.denote (r : Realm) : Property → LiteralDefinition
  | .shorthand s x => .shorthand s (x.denote r)
  | .oversizedShorthand name => .oversizedShorthand name
  | .pair name x => .pair (name.denote r) (x.denote r) (x.named r)
  | .spread x => .spread (x.denote r)
  | .method tree name kind => .method (defineObjectLiteralMethod tree (name.denote r) kind)
  | .generatorMethod tree name => .method (defineObjectLiteralGeneratorMethod tree (name.denote r))

def Property.denoteAll (r : Realm) : List Property → List LiteralDefinition
  | [] => []
  | p :: ps => p.denote r :: Property.denoteAll r ps

def MethodKey.denote (r : Realm) : MethodKey → MethodName
  | .property name => .property (name.denote r)
  | .privateIdentifier d => .privateIdentifier d

def Member.denote (r : Realm) : Member → ClassMember
  | .method tree name kind => .method tree (name.denote r) kind
  | .generatorMethod tree name => .generatorMethod tree (name.denote r)
  | .field name init path => .field (name.denote r) init path
  | .block body path => .block body path
  | .empty => .empty

def ClassElement.denote (r : Realm) : ClassElement → ClassElementSyntax
  | .mk node member => ⟨node,member.denote r⟩

def ClassElement.denoteAll (r : Realm) : List ClassElement → List ClassElementSyntax
  | [] => []
  | e :: es => e.denote r :: ClassElement.denoteAll r es

def Code.rhsOpt (r : Realm) : Option Code → Option AssignmentRhs
  | none => none
  | some x => some (rhsOf (x.named r) (x.denote r))

def Pattern.denote (r : Realm) : Pattern → InitializePattern
  | .object strict items rest =>
    Destructuring.objectPattern r strict (PatProperty.denoteAll r items) (Target.denoteOpt r rest)
  | .array strict items trailing rest =>
    Destructuring.arrayPattern r strict (PatEntry.denoteAll r items) trailing (Target.denoteOpt r rest)

def Target.denote (r : Realm) : Target → PatternTarget
  | .bindingName n => .bindingName n
  | .binding p => .binding ⟨p.names,p.denote r,p.containsExpression⟩
  | .expression x name => .expression (x.denote r) name
  | .assignment p => .assignment ⟨fun v => p.denote r v none⟩

def Target.denoteOpt (r : Realm) : Option Target → Option PatternTarget
  | none => none
  | some t => some (t.denote r)

def PatElement.denote (r : Realm) : PatElement → PatternElement
  | .mk t init => ⟨t.denote r,Code.rhsOpt r init⟩

def PatProperty.denote (r : Realm) : PatProperty → PatternProperty
  | .mk name e => ⟨name.denote r,e.denote r⟩

def PatProperty.denoteAll (r : Realm) : List PatProperty → List PatternProperty
  | [] => []
  | p :: ps => p.denote r :: PatProperty.denoteAll r ps

def PatEntry.denote (r : Realm) : PatEntry → PatternEntry
  | .mk holes e => ⟨holes,e.denote r⟩

def PatEntry.denoteAll (r : Realm) : List PatEntry → List PatternEntry
  | [] => []
  | e :: es => e.denote r :: PatEntry.denoteAll r es
end

def Code.rhs (r : Realm) (c : Code) : AssignmentRhs := rhsOf (c.named r) (c.denote r)

/-- NamedEvaluation is available exactly for anonymous function and class
definitions. -/
theorem Code.named_isSome (r : Realm) (c : Code) : (c.named r).isSome = c.anonymousFunction := by
  cases c with
  | function _ b | generator _ b | «class» _ _ _ _ b => cases b <;> rfl
  | _ => rfl

theorem Code.named_none {c : Code} (plain : c.anonymousFunction = false) (r : Realm) :
    c.named r = none := by
  have h := c.named_isSome r
  rw [plain] at h
  cases e : c.named r
  · rfl
  · rw [e] at h; cases h

section
variable (r : Realm)

@[simp] theorem Code.denoteAll_eq (xs : List Code) :
    Code.denoteAll r xs = xs.map (Code.denote r) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [Code.denoteAll,ih,List.map_cons]

@[simp] theorem Arg.denoteAll_eq (xs : List Arg) :
    Arg.denoteAll r xs = xs.map (Arg.denote r) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [Arg.denoteAll,ih,List.map_cons]

@[simp] theorem Step.denoteAll_eq (xs : List Step) :
    Step.denoteAll r xs = xs.map (Step.denote r) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [Step.denoteAll,ih,List.map_cons]

@[simp] theorem ClassElement.denoteAll_eq (xs : List ClassElement) :
    ClassElement.denoteAll r xs = xs.map (ClassElement.denote r) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [ClassElement.denoteAll,ih,List.map_cons]

@[simp] theorem Element.denoteAll_eq (xs : List Element) :
    Element.denoteAll r xs = xs.map (Element.denote r) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [Element.denoteAll,ih,List.map_cons]

@[simp] theorem Property.denoteAll_eq (xs : List Property) :
    Property.denoteAll r xs = xs.map (Property.denote r) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [Property.denoteAll,ih,List.map_cons]

@[simp] theorem PatProperty.denoteAll_eq (xs : List PatProperty) :
    PatProperty.denoteAll r xs = xs.map (PatProperty.denote r) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [PatProperty.denoteAll,ih,List.map_cons]

@[simp] theorem PatEntry.denoteAll_eq (xs : List PatEntry) :
    PatEntry.denoteAll r xs = xs.map (PatEntry.denote r) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [PatEntry.denoteAll,ih,List.map_cons]

theorem Target.denoteOpt_eq (t : Option Target) : Target.denoteOpt r t = t.map (Target.denote r) := by
  cases t <;> rfl

theorem Code.rhsOpt_eq (c : Option Code) :
    Code.rhsOpt r c = c.map fun x => rhsOf (x.named r) (x.denote r) := by
  cases c <;> rfl
end

/-- A PropName is computed exactly when its denotation is. -/
@[simp] theorem PropName.computed_denote (r : Realm) (k : PropName) :
    (k.denote r).computed = k.isComputed := by
  cases k with
  | decimal ds => simp only [PropName.denote]; split <;> rfl
  | _ => rfl

def ClassElement.node : ClassElement → Grammar.Node
  | .mk node _ => node

def ClassElement.member : ClassElement → Member
  | .mk _ member => member

@[simp] theorem ClassElement.denote_node (r : Realm) (e : ClassElement) :
    (e.denote r).node = e.node := by
  cases e; rfl

/-- Intermediate results of the lowering of array and object literals. -/
inductive LiteralPiece : Type 1 where
  | elision (width : Nat)
  | spread (x : Code)
  | elements (items : List Element)
  | propertyName (name : PropName)
  | definition (item : Property)
  | definitions (items : List Property)


/-- A lowered expression. The evaluation is data; the static semantics
that the parent productions consult are recorded alongside it. -/
structure Expr : Type 1 where
  code : Code
  target : Syntax.Target := .invalid
  identifier : Option JSString := none
  oversizedIdentifier : Option OversizedName := none
  isIdentifierRef : Bool := false
  privateRef : Bool := false
  functionDefinition : Bool := false

def Expr.eval (x : Expr) (r : Realm) : Evaluation := x.code.denote r

/-- The denotation of a lowered expression's code is its evaluation. -/
theorem Expr.denote_code (x : Expr) (r : Realm) : x.code.denote r = x.eval r := rfl
def Expr.named (x : Expr) (r : Realm) := x.code.named r
def Expr.rhs (x : Expr) (r : Realm) : AssignmentRhs := x.code.rhs r

/-- The right-hand side by cases on NamedEvaluation, as for the closure
lowering. -/
theorem Expr.rhs_eq (x : Expr) (r : Realm) :
    x.rhs r = match x.named r with
      | some make => .anonymous (x.eval r) (fun s => make (.inl (.str s)))
      | none => .expression (x.eval r) := rfl

def Expr.isAnonymousFunctionDefinition (x : Expr) := x.code.anonymousFunction
def Expr.hasName (x : Expr) := x.functionDefinition && !x.code.anonymousFunction
def Expr.assignedName (x : Expr) := if x.isIdentifierRef then x.identifier else none

end IR
end Ecma262.Runtime
