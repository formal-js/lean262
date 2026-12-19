module

public import Ecma262.Runtime.IteratorRecord

@[expose] public section

namespace Ecma262.Runtime

inductive IteratorLazyMethod where
  | concat | chunks | drop | filter | flatMap | map | take | windows
  deriving DecidableEq, Repr

/-- Iterator.concat obtains the method immediately, but does not open
the iterable until its turn in the concatenation. -/
structure LazyIterable where
  openMethod : ObjectId
  iterable : ObjectId

/-- The continuation at suspendedStart or at a Yield. For map and filter
the saved counter is absent initially and is incremented only on resumption.
In flatMap the counter belongs to the active inner iterator. -/
inductive LazyState where
  | concat (unopened : List LazyIterable) (active : Option IteratorRecord)
  | chunks (it : IteratorRecord) (size : Nat)
  | drop (it : IteratorRecord) (remaining : Number)
  | filter (it : IteratorRecord) (predicate : Value) (previous : Option Number)
  | flatMap (it : IteratorRecord) (mapper : Value) (counter : Number)
      (inner : Option IteratorRecord)
  | map (it : IteratorRecord) (mapper : Value) (previous : Option Number)
  | take (it : IteratorRecord) (remaining : Number)
  | windows (it : IteratorRecord) (size : Nat) (allowPartial : Bool) (buffer : List Value)
  | lastPartial

/-- IteratorCloseAll visits this list in reverse order. A final short
chunk or window is yielded after the source has already reported done. -/
def LazyState.openIterators : LazyState → List IteratorRecord
  | .concat _ active => active.toList
  | .chunks it _ | .drop it _ | .filter it .. | .map it .. | .take it _ | .windows it .. => [it]
  | .flatMap it _ _ inner => it :: inner.toList
  | .lastPartial => []

end Ecma262.Runtime
