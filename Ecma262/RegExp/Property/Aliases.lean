module

public import Ecma262.RegExp.Property.Names
public import Ecma262.RegExp.CharSet.Base
public import Ecma262.Grammar.Tree

@[expose] public section

namespace Ecma262.RegExp
open Property.Data

/-- Partial versions of the two matching operations return none exactly
where an assertion about the spelling would fail. This also provides
the spelling checks used by the static semantics. -/
def unicodeMatchProperty (m : Mode) (p : List Nat) : Option (List Nat) :=
  (if m == .unicodeSets then stringsAlias p else none) <|> nonbinaryAlias p <|> binaryAlias p

def unicodeMatchPropertyValue (canonical value : List Nat) : Option (List Nat) :=
  if canonical == spelling "General_Category" then categoryAlias value
  else if canonical == spelling "Script" || canonical == spelling "Script_Extensions" then
    scriptAlias value
  else none

def propertyMayContainStrings (text : List Nat) : Bool := (stringsAlias text).isSome

namespace Property

inductive Expression where
  | loneCategory (category : List Nat)
  | named (property value : List Nat)
  | binary (property : List Nat)
  | strings (property : List Nat)
  deriving DecidableEq

/-- The matched text excludes the escape's braces. A lone General_Category
alias and the explicit property-value form have different compilation rules. -/
def parse (m : Mode) (text : List Nat) : Option Expression := do
  guard (hasEitherUnicodeFlag m)
  let name := text.takeWhile (· != 61)
  match text.dropWhile (· != 61) with
  | [] =>
    if let some category := unicodeMatchPropertyValue (spelling "General_Category") name then
      return .loneCategory category
    let p ← unicodeMatchProperty m name
    if propertyMayContainStrings name then return .strings p
    guard (binaryAlias name).isSome
    return .binary p
  | _ :: value =>
    let p ← unicodeMatchProperty m name
    return .named p (← unicodeMatchPropertyValue p value)

end Property

def validPropertyExpression (unicodeSets : Bool) (node : Grammar.Node) : Bool :=
  (Property.parse (if unicodeSets then .unicodeSets else .unicode) node.text).isSome

end Ecma262.RegExp
