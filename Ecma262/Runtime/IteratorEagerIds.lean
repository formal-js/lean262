module

public import Ecma262.Values

@[expose] public section

namespace Ecma262.Runtime

inductive IteratorEagerMethod where
  | fromSource | wrapNext | wrapReturn
  | getConstructor | setConstructor | getTag | setTag | dispose
  | every | find | forEach | includes | join | reduce | some | toArray
  deriving DecidableEq, Repr

end Ecma262.Runtime
