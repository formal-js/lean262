module

public import Ecma262.Grammar.TriviaAudit.WebSpace.Coverage

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TriviaAudit.WebSpace

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private def scanned (g : Goal) (src : Source) (c : Config := {annexB := true}) :
    Option (Source × Bool) :=
  match webSpace c g src with
  | some (.found chunk rest _ (.isTrue _)) => some (rest,containsLT chunk)
  | _ => none

-- Plain CRLF consumes just the CR in one lexical step. If the pair
-- heads an HTML close comment, that single step also consumes the LF.
example : scanned .div [13,10,120] = some ([10,120],true) := by decide +kernel
example : scanned .div [13,10,45,45,62,120,13,10] = some ([13,10],true) := by decide +kernel

-- The whitespace and same-line padded case belongs to the initial goal.
example : scanned .initial [65279,32,47,42,42,47,9,45,45,62,120,8232] =
    some ([8232],false) := by decide +kernel
example : scanned .regexp [65279,32,47,42,42,47,9,45,45,62,120,8232] =
    some ([32,47,42,42,47,9,45,45,62,120,8232],false) := by decide +kernel

-- A line at the front permits the close comment even after a token.
example : scanned .regexpOrTail [8232,32,47,42,42,47,9,45,45,62,120,8233,121] =
    some ([8233,121],true) := by decide +kernel

-- A newline inside the later block prevents absorption of *any* padding.
example : scanned .divOrTail [10,9,47,42,8233,42,47,45,45,62] =
    some ([9,47,42,8233,42,47,45,45,62],true) := by decide +kernel

-- A bare close marker can be trivia only at the initial goal, whereas
-- an opening marker can be trivia even after an ordinary token.
example : scanned .initial [45,45,62,97,10] = some ([10],false) := by decide +kernel
example : scanned .div [45,45,62,97,10] = none := by decide +kernel
example : scanned .div [60,33,45,45,97,10] = some ([10],false) := by decide +kernel
example : scanned .regexp [60,33,45] = none := by decide +kernel
example : scanned .initial [60,33,45,45,97,10] {annexB := true,moduleGoal := true} =
    none := by decide +kernel
example : scanned .initial [10,45,45,62] {} = none := by decide +kernel

-- The combined selector must keep the ordinary and web endpoints
-- distinct, including for a web-enabled realm parsing module source.
private def selected (c : Config) (g : Goal) (src : Source) : Option Source :=
  match fastTrivia c g src with
  | some (.found _ rest _ (.isTrue _)) => some rest
  | _ => none

example : selected {annexB := true} .div [47,42,10,42,47,45,45,62,120,10] =
    some [10] := by decide +kernel
example : selected {annexB := true,moduleGoal := true} .div [47,42,10,42,47,45,45,62,120,10] =
    some [45,45,62,120,10] := by decide +kernel
example : selected {} .initial [13,10,45,45,62] = some [10,45,45,62] := by decide +kernel
example : selected {annexB := true} .initial [13,10,45,45,62] = some [] := by decide +kernel
example : selected {} .regexp [47,47,10] = some [10] := by decide +kernel
example : selected {annexB := true} .initial [35,33,120,13] = some [13] := by decide +kernel
example : selected {annexB := true} .regexp [35,33,120,13] = none := by decide +kernel
example : selected {} .regexp [47,42,47] = none := by decide +kernel

end Ecma262.Grammar.TriviaAudit.WebSpace
