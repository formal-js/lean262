module

public import Ecma262.Runtime.Generator
public import Ecma262.Runtime.IR
public import Ecma262.Grammar.Refinement
public import Ecma262.Runtime.Arguments

@[expose] public section

namespace Ecma262.Runtime
open Grammar

/-- A FormalParameter or FunctionRestParameter, lowered to data. Its
initializer and pattern denote their closures when the parameters are
bound. -/
inductive Parameter : Type 1 where
  | mk (name : JSString) (init : Option IR.Code) (rest : Bool)
  | pattern (p : IR.Pattern) (init : Option IR.Code) (rest : Bool)

def Parameter.names : Parameter → List JSString
  | .mk n .. => [n]
  | .pattern p .. => p.names

def parameterNames (params : List Parameter) := params.flatMap Parameter.names
def simpleParameters (params : List Parameter) :=
  params.all fun p => match p with
    | .mk _ none false => true
    | _ => false

def containsExpression (params : List Parameter) : Bool :=
  params.any fun p => match p with
    | .mk _ init _ => init.isSome
    | .pattern b init _ => init.isSome || b.containsExpression

def Parameter.isRest : Parameter → Bool
  | .mk _ _ rest | .pattern _ _ rest => rest

/-- Section 15.1.1 in the pinned draft applies the non-simple duplicate
check only to FormalParameters : FormalParameterList. The comma and rest
alternatives are separate productions despite the broader explanatory note.
A trailing comma is the one distinction erased by flattening the parameters.
Strict code and UniqueFormalParameters require uniqueness on every branch. -/
def requiresUniqueParameterNames (strict unique : Bool) (params : List Parameter)
    (trailingComma : Bool) : Bool :=
  let plainList := !params.isEmpty && !trailingComma && !params.any Parameter.isRest
  strict || unique || (plainList && !simpleParameters params)

def validParameterNames (strict unique : Bool) (params : List Parameter)
    (trailingComma : Bool := false) : Bool :=
  decide (parameterNames params).Nodup ||
    !requiresUniqueParameterNames strict unique params trailingComma

def Parameter.target : Parameter → IR.Target
  | .mk n .. => .bindingName n
  | .pattern p .. => .binding p

def Parameter.initializer : Parameter → Option IR.Code
  | .mk _ init _ | .pattern _ init _ => init

def initializeParameter (r : Realm) (env : Option EnvId) (strict : Bool)
    (it : IteratorRecord) (p : Parameter) : Program (IteratorRecord.Reply Unit) :=
  if p.isRest then Destructuring.iteratorRest r strict env it (p.target.denote r)
  else Destructuring.iteratorElement r strict env it ((IR.PatElement.mk p.target p.initializer).denote r)

/-- FunctionDeclarationInstantiation uses the intrinsic %GeneratorPrototype.next%
even if user code has replaced a prototype property. The list iterator
never escapes to user code and is not closed on parameter failure. -/
def bindParameters (r : Realm) (params : List Parameter) (args : List Value)
    (env : EnvId) (duplicates strict : Bool) : Program Unit := do
  let mut it ← createListIteratorRecord r args
  let usedEnv := if duplicates then none else some env
  for p in params do
    let (next,reply) ← initializeParameter r usedEnv strict it p
    if let .error e := reply then return ← .fail e
    it := next

end Ecma262.Runtime
