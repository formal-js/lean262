module

public import Ecma262.Environment

@[expose] public section

namespace Ecma262.Runtime

inductive DisposableMethod where
  | adopt | «defer» | dispose | disposed | move | use
  deriving DecidableEq, Repr

def DisposableMethod.arity : DisposableMethod → Nat
  | .adopt => 2
  | .«defer» | .use => 1
  | .dispose | .disposed | .move => 0

/-- A successful move transfers the existing resource list and leaves an
empty one in its place. An in-flight AddDisposableResource may still refer
to the original list when a @@dispose getter calls move. The forwarding
link preserves that reference, and is never used by a new public call. -/
structure DisposableSlots where
  disposed : Bool := false
  resources : List DisposableResource := []
  movedTo : Option ObjectId := none

end Ecma262.Runtime
