module

public import Ecma262.Runtime.IteratorLazyIds

@[expose] public section

namespace Ecma262.Runtime

inductive ZipMode where
  | shortest | longest | strict
  deriving DecidableEq

structure ZipState where
  slots : List (Option IteratorRecord)
  mode : ZipMode
  padding : List Value
  keys : Option (List Key)

inductive HelperState where
  | lazy (state : LazyState)
  | zip (state : ZipState)

def HelperState.openIterators : HelperState → List IteratorRecord
  | .lazy s => s.openIterators
  | .zip z => z.slots.filterMap id

inductive HelperStatus where
  | suspendedStart (s : HelperState)
  | suspendedYield (s : HelperState)
  | executing
  | completed

end Ecma262.Runtime
