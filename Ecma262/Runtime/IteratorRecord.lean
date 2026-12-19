module

public import Ecma262.Values

@[expose] public section

namespace Ecma262.Runtime

structure IteratorRecord where
  iterator : ObjectId
  nextMethod : Value
  done : Bool := false

end Ecma262.Runtime
