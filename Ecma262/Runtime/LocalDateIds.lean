module

public import Ecma262.Runtime.DateMethodIds

@[expose] public section

namespace Ecma262.Runtime
inductive LocalDateMethod where
  | getDay | get (field : DateComponent) | getTimezoneOffset
  | set (field : DateComponent)
  | toDateString | toTimeString | toString
  | getYear | setYear
  deriving DecidableEq
end Ecma262.Runtime
