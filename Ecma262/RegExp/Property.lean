module

public import Ecma262.RegExp.CharSet.Case
public import Ecma262.RegExp.Property.Aliases
public import Ecma262.RegExp.Property.Categories
public import Ecma262.RegExp.Property.Binary
public import Ecma262.RegExp.Property.Scripts
public import Ecma262.RegExp.Property.Extensions
public import Ecma262.RegExp.Property.Emoji

@[expose] public section

namespace Ecma262.RegExp
namespace Property
open Data

def namedCharacters (p v : List Nat) : Option (Nat → Bool) :=
  if p == spelling "General_Category" then category v
  else if p == spelling "Script" then script v
  else if p == spelling "Script_Extensions" then extensions v
  else none

def characters (m : Mode) (predicate : Nat → Bool) : CharSet m :=
  .characters (fun c => predicate c.val = true)

def strings (predicate : List Nat → Bool) : (m : Mode) → Option (CharSet m)
  | .unicodeSets => some (.strings (fun xs => predicate (xs.map Fin.val) = true))
  | _ => none

/-- The draft's lone General_Category branch returns directly. The explicit
property/value branch and binary properties use MaybeSimpleCaseFolding. -/
def compile (m : Mode) (ignoreCase : Bool) (expression : Expression) : Option (CharSet m) := do
  match expression with
  | .loneCategory v => return characters m (← category v)
  | .named p v => return maybeSimpleCaseFolding ignoreCase (characters m (← namedCharacters p v))
  | .binary p => return maybeSimpleCaseFolding ignoreCase (characters m (← binary p))
  | .strings p => return maybeSimpleCaseFolding ignoreCase (← strings (← emoji p) m)

end Property

/-- Compile the source text inside the braces. Invalid aliases, properties
outside the flag's domain, and negative string escapes have no valid result. -/
def propertyEscape (m : Mode) (ignoreCase negative : Bool) (text : List Nat) :
    Option (CharSet m) := do
  let expr ← Property.parse m text
  if negative && propertyMayContainStrings text then return ← none
  let set ← Property.compile m ignoreCase expr
  return if negative then characterComplement ignoreCase set else set

end Ecma262.RegExp
