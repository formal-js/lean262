module

public import Ecma262.RegExp.Reader.Escape.Mixed.Fallback
public import Ecma262.RegExp.Reader.Escape.Numeral

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Periodic
open Grammar

/-- A non-capturing group followed by an exact repetition count. -/
def grouped (body : Units) (n : Nat) : Units :=
  [40,63,58] ++ body ++ [41,123] ++ digits decimal n ++ [125]

def pairSpelling (n : Nat) : Units :=
  grouped [92,117,50,48,50,56,92,117,50,48,50,57] n

def pairPoints (n : Nat) : Source :=
  [40,63,58,92,117,50,48,50,56,92,117,50,48,50,57,41] ++ Slashes.braces (Slashes.numeral n)

end Ecma262.RegExp.Reader.Respell.Periodic
