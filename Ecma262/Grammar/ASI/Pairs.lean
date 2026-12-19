module

public import Ecma262.Grammar.ASI.Prefix

@[expose] public section

namespace Ecma262.Grammar.LexicalDeterminism

/-- Every generated syntactic lookahead that can inspect a second token.
The async-function test alone also observes the intervening line break. -/
inductive Pair where
  | asyncFunction | asyncOf | usingOf | letBracket
  deriving DecidableEq

def Pair.first : Pair → List Nat
  | .asyncFunction | .asyncOf => [97,115,121,110,99]
  | .usingOf => [117,115,105,110,103]
  | .letBracket => [108,101,116]

def Pair.second : Pair → List Nat
  | .asyncFunction => [102,117,110,99,116,105,111,110]
  | .asyncOf | .usingOf => [111,102]
  | .letBracket => [91]

def Pair.test (p : Pair) : List Look :=
  .word [p.first] :: (if p == .asyncFunction then [.noLT] else []) ++ [.word [p.second]]

def Pair.matches (p : Pair) (t : Token) (tail : Stream) := ahead p.test (t :: tail)

theorem Pair.match_iff (p : Pair) (t : Token) (tail : Stream) :
    p.matches t tail = true ↔ t.text.map Fin.val = p.first ∧
      ∃ u rest, tail = u :: rest ∧ u.text.map Fin.val = p.second ∧
        (p = .asyncFunction → u.lineBefore = false) := by
  cases tail <;> cases p <;> simp [Pair.matches,test,ahead,sameLine,and_comm]

/-- A virtual semicolon breaks precisely the matching two-token
lookaheads at the previous input position. -/
def across (before : Stream) (t : Token) : Bool :=
  before.getLast?.any fun prev =>
    [Pair.asyncFunction,.asyncOf,.usingOf,.letBracket].any fun p => p.matches prev [t]

end Ecma262.Grammar.LexicalDeterminism
