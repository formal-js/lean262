module

public import Ecma262.RegExp.CharSet.Compile
public import Ecma262.RegExp.Property

@[expose] public section

namespace Ecma262.RegExp

/-- CompileToCharSet including Unicode properties of characters and strings.
The caller supplies a matched, statically valid production and its flags. -/
def compileToCharSet (m : Mode) (ignoreCase : Bool) (node : Grammar.Node)
    (annexB : Bool := false) : Option (CharSet m) :=
  compileToCharSetWith propertyEscape m ignoreCase node annexB

def compileCharacterClass (m : Mode) (ignoreCase : Bool) (node : Grammar.Node)
    (annexB : Bool := false) : Option (ClassResult m) :=
  compileCharacterClassWith propertyEscape m ignoreCase node annexB

end Ecma262.RegExp
