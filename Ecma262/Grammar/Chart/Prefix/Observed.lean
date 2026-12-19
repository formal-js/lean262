module

public import Ecma262.Grammar.Chart.Prefix.Decisions
public import Ecma262.Grammar.ASI

@[expose] public section

namespace Ecma262.Grammar.Chart.Prefix
open ASI

def insertable : Filter := fun role kind =>
  insertSemicolon role (.restricted true) && kind == none

abbrev cursor (goal : NT) (args : List Argument) (before : Stream) : Point :=
  ⟨fun _ => false,.other,[.call goal args],before,some false⟩

theorem preserved_iff (c : Config) (goal : NT) (args : List Argument)
    (before : Stream) (t : Token) (active : LexicalDeterminism.across before t = true) :
    Graph.Path (Edge c t []) (Hit c semi insertable) (cursor goal args before) ↔
      preserves c goal args before t := by
  rw [observed_iff]
  simp [preserves,active,permitsGap,insertable,atObserved,and_assoc]

end Ecma262.Grammar.Chart.Prefix
