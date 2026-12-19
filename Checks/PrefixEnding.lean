import Ecma262.Grammar.Chart.Prefix.Ending
import Ecma262.Grammar.Chart.Prefix.Await
import Ecma262.Grammar.ASI

namespace Checks.PrefixEnding
open Ecma262 Grammar ASI Chart

private def token (ps : Source) : Token := ⟨ps,false,[]⟩
private def accessor : Stream :=
  [token [103,101,116],token [97,119,97,105,116],token [40],token [41],
   token [123],token [125],token [44]]

-- A completed accessor named await leaves the earlier await search positive.
example : Prefix.Await.possible accessor (token [115,101,116]) = true := by decide
example : Prefix.Ending.possible accessor = false := by decide

theorem comma (before : Stream) (t : Token) (rest : Stream) :
    ¬restrictedToken c goal args (before ++ [token [44]]) t rest := by
  intro hit
  have bad := Prefix.Ending.necessary hit
  rw [Prefix.Ending.possible,List.getLast?_append] at bad
  contradiction

theorem copied (before : Stream) (t : Token) (rest : Stream) :
    ¬mandatory c goal args (before ++ [token [44]]) t rest :=
  fun m => comma before t rest m.2.1

-- Never suppress a genuine candidate just because it starts with an operator.
example : Prefix.Ending.possible [token [43,43]] = true := by decide
example : Prefix.Ending.possible [token [45,45]] = true := by decide
example : Prefix.Ending.possible [token [41]] = true := by decide
example : Prefix.Ending.possible [token [125]] = true := by decide
example : Prefix.Ending.possible [token [114,101,116,117,114,110]] = true := by decide
example : Prefix.Ending.possible [token [61]] = false := by decide
example : Prefix.Ending.possible [token [40]] = false := by decide
example : Prefix.Ending.possible [token [43]] = false := by decide

end Checks.PrefixEnding
