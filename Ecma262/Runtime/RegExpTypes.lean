module

public import Ecma262.RegExp.Input
public import Ecma262.Environment

@[expose] public section

namespace Ecma262.Runtime

structure RegExpIterator where
  matcher : ObjectId
  string : JSString
  global : Bool
  fullUnicode : Bool
  done : Bool := false

inductive RegExpMethod where
  | escape | exec | test | toString | source | flags | hasFlag (unit : Unit16)
  | matchOne | matchAll | replace | search | split | iteratorNext | compile

inductive StringPatternMethod where
  | matchOne | matchAll | search
  deriving DecidableEq

end Ecma262.Runtime
