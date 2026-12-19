module

public import Ecma262.Properties

@[expose] public section

namespace Ecma262.Runtime.Enumeration

/- Specification-level obligations on relaxed implementations. A policy
above selects an order and produces each result immediately. The draft
also permits mechanics that process several properties before delivering
a result. Keep a separate queue of such processed enumerable names. -/
structure Frontier where
  current : Option ObjectId
  unprocessed : Option (List JSString) := none
  visited : List JSString := []
  ready : List JSString := []
  delivered : List JSString := []

/-- A non-enumerable property suppresses the corresponding inherited
name just like an enumerable property. Absence does not record a visit. -/
def Frontier.process (f : Frontier) (name : JSString) (rest : List JSString) :
    Option Property → Frontier
  | none => {f with unprocessed := some rest}
  | some p => {f with
      unprocessed := some rest,visited := name :: f.visited,
      ready := if p.enumerable then name :: f.ready else f.ready}

/-- A private implementation choice. It cannot supply a descriptor,
prototype, key snapshot or other result of a JavaScript operation.
Selecting a pending key names its position by its left and right lists. -/
inductive Action where
  | ownKeys
  | refresh (additions : List JSString)
  | take (left : List JSString) (name : JSString) (right : List JSString)
  | parent

/-- A finite proposal for one successful next call. An emit selects a
key from the buffer of already processed enumerable properties. -/
inductive Plan where
  | more (action : Action) (tail : Plan)
  | emit (left : List JSString) (name : JSString) (right : List JSString)
  | done

end Ecma262.Runtime.Enumeration
