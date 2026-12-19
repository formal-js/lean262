module

public import Ecma262.RegExp.Property.Aliases

@[expose] public section

namespace Ecma262.RegExp
open Grammar

/-- This is the syntactic MayContainStrings test. It examines both
operands of intersection, but only the minuend of subtraction. A class
string of length zero counts as a string, as does a length above one. -/
def mayContainStrings (node : Node) : Bool :=
  node.fold fun n below =>
    match n with
    | .production .UnicodePropertyValueExpression _ _ [_] => propertyMayContainStrings n.text
    | .production .CharacterClassEscape _ _ [op,_,_] => op.text == [112,123] && below.any id
    | .production .NestedClass _ _ [opening,_,_] => opening.text != [91,94] && below.any id
    | .production .NestedClass _ _ [_,_] => below.any id
    | .production .ClassContents .. | .production .ClassSetExpression ..
    | .production .ClassSetOperand .. | .production .ClassUnion ..
    | .production .ClassStringDisjunction .. | .production .ClassStringDisjunctionContents .. =>
      below.any id
    | .production .ClassIntersection .. =>
      match below with
      | [left,_,right] => left && right
      | _ => false
    | .production .ClassSubtraction .. => below.headD false
    | .production .ClassString _ _ [] => true
    | .production .ClassString .. => below.any id
    | .production .NonEmptyClassString _ _ children => children.length == 2
    | _ => false

end Ecma262.RegExp
