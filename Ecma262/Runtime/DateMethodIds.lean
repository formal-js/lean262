module

@[expose] public section

namespace Ecma262.Runtime

inductive DateComponent where
  | fullYear | month | date | hours | minutes | seconds | milliseconds
  deriving DecidableEq

inductive DateMethod where
  | getTime | valueOf | getUTCDay | getUTC (field : DateComponent)
  | setTime | setUTC (field : DateComponent)
  | toISOString | toUTCString | toJSON | toPrimitive
  deriving DecidableEq

end Ecma262.Runtime
