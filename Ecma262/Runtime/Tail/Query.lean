module

public import Ecma262.Grammar.Contains
public import Ecma262.Runtime.Tail

@[expose] public section

namespace Ecma262.Runtime.Tail
open Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

/-- The specific call is an occurrence in the enclosing parse. A refined
CallMemberExpression still designates the containing CallExpression.
Two identical source spellings at different addresses are distinct. -/
def invokes : Node → Bool
  | .production .CallExpression _ _ [.production .CallMemberExpression ..]
  | .production .CallExpression _ _ [.production .CoverCallExpressionAndAsyncArrowHead ..]
  | .production .CallExpression _ _ [.production .CallExpression ..,.production .Arguments ..]
  | .production .CallExpression _ _ [.production .CallExpression ..,.production .TemplateLiteral ..]
  | .production .MemberExpression _ _ [.production .MemberExpression ..,.production .TemplateLiteral ..]
  | .production .OptionalChain _ _ [.terminal _,.production .Arguments ..]
  | .production .OptionalChain _ _ [.production .OptionalChain ..,.production .Arguments ..] => true
  | _ => false

/-- HasCallInTailPosition specialized to an occurrence address. The
address chooses a unique arm when the production takes a disjunction. -/
def hasCallInTailPosition (x : Node) : List Nat → Bool
  | [] => invokes x
  | i::rest =>
    match x.children[i]? with
    | none => false
    | some y => x.symbol.any fun nt => child nt x.children i && hasCallInTailPosition y rest

def bodySite (x : Node) : Bool :=
  [some NT.FunctionBody,some NT.ConciseBody,some NT.AsyncConciseBody].contains x.symbol

def permits (parent : Option NT) (x : Node) : Bool :=
  x.symbol == some .ConciseBody ||
    (x.symbol == some .FunctionBody &&
      ![some NT.GeneratorBody,some NT.AsyncFunctionBody,some NT.AsyncGeneratorBody].contains parent)

structure Site where
  parent : Option NT
  body : Node
  address : List Nat

/-- Search the suffix first, so that a function boundary masks the
surrounding function even when the new body is async or a generator. -/
def nearest (parent : Option NT) (x : Node) : List Nat → Option Site
  | [] => none
  | i::rest => do
    let y ← x.children[i]?
    match nearest x.symbol y rest with
    | some inner => return inner
    | none => if bodySite x then some ⟨parent,x,i::rest⟩ else none

def Site.hasTailCall (s : Site) :=
  permits s.parent s.body && hasCallInTailPosition s.body s.address

/-- The queried occurrence is in the parse rooted at x. Strictness
uses the source's actual origin, including direct eval inheritance. -/
def isInTailPosition (origin : StrictOrigin) (x : Node) (address : List Nat) : Bool :=
  isStrict origin x address == some true && (nearest none x address).any Site.hasTailCall

end Ecma262.Runtime.Tail
