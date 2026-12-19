module

public import Ecma262.Grammar.TriviaAudit.WebFast

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TriviaAudit.WebFast

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private def left (g : Goal) (src : Source) (moduleGoal : Bool := false) : Option Source :=
  match webFast {annexB := true, moduleGoal} g src with
  | some (.found _ rest _ (.isTrue _)) => some rest
  | _ => none

-- /**/-->x breaks differently after a token and at the start of the script.
example : left .initial [47,42,42,47,45,45,62,120] = some [] := by decide +kernel
example : left .regexp [47,42,42,47,45,45,62,120] = some [45,45,62,120] := by decide +kernel

-- A line break inside the first block enables the suffix even in div
-- mode. It may span whitespace, another block, and non-ASCII spaces.
example : left .div [47,42,10,42,47,32,47,42,42,42,47,160,45,45,62,120,8233,121] =
    some [8233,121] := by decide +kernel

-- A line break inside a *later* block blocks the suffix as a whole.
example : left .div [47,42,13,42,47,32,47,42,8232,42,47,45,45,62] =
    some [32,47,42,8232,42,47,45,45,62] := by decide +kernel

-- Module source and missing delimiters both route back to generic lookup.
example : left .initial [47,42,10,42,47,45,45,62] true = none := by decide +kernel
example : left .initial [47,42,47] = none := by decide +kernel

end Ecma262.Grammar.TriviaAudit.WebFast
