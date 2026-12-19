import Ecma262.Grammar.Chart.Contextual.Fast
import Ecma262.Grammar.Chart.Prefix
import Ecma262.Grammar.Chart.Reject
import Ecma262.Grammar.ASI.Examples.Debugger

namespace Checks.ChartContextual

open Ecma262 Grammar Grammar.Chart Grammar.ASI Grammar.ASI.Examples
open Grammar.ASI.Examples.Debugger (keyword)

theorem exact_spans (a : Contextual c goal args src) :
    written a.marks a.tokens = a.original ∧ a.marks.length = a.tokens.length ∧
    ∃ trailing, rawTokens a.original ++ trailing = src :=
  ⟨a.restore,a.count,a.lexed.scan.reconstruct⟩

theorem zero_tokens (c : Config) (g : NT) (args : List Argument)
    (find : Lookup c ε) (oracle : ContextOracle c g args ε) (bits : List Bool) :
    lexContextual find oracle [] bits =
      ContextSearch.tryChoices (fun b => .ok (some (.eof b))) (InsertionStrategy.decisions bits 0 [] none) := by
  unfold lexContextual searchContextual
  rw [ContextSearch.scanFromSource]

theorem insertion_before_closing_brace (i : Nat) (before : Grammar.Stream)
    (rest pending : Source) :
    InsertionStrategy.copyFirst i before (some ⟨125 :: rest,false,pending⟩) = [false,true] := by
  simp [InsertionStrategy.copyFirst,InsertionStrategy.feasible]

theorem deferred_error (e : ε) (a : α) :
    ContextSearch.tryChoices (fun b => if b then .ok (some a) else .error e) [false,true] =
      .ok (some a) := rfl

theorem no_silent_rejection (e : ε) :
    ContextSearch.tryChoices (α := Unit) (fun b => if b then .ok none else .error e) [false,true] =
      .error e := rfl

/-- These concrete queries are verified by the chart, including the
absence of every unwanted token kind. Fuel exhaustion is an error. -/
private def find := lookup {} 200000

private def oracle (g : NT) (syn : LexicalAudit.syntactic g = true) :
    ContextOracle {} g [] CheckFailure := fun before first =>
  selectGoal syn before first (fun t test =>
    ask {} g [] before t [] none test 200000)

private def debug := oracle .DebuggerStatement (by decide)
private def script := oracle .Script (by decide)

private def showLex (ctx : ContextOracle {} g [] CheckFailure) (src : Source) (bits : List Bool)
    (reject : RejectOracle {} g [] CheckFailure := noRejections) :
    Option (Option (Grammar.Stream × Grammar.Stream × List Bool)) :=
  (lexContextual find ctx src bits reject).toOption.map
    (fun result => result.map fun a => (a.original,a.tokens,a.marks))

#guard showLex script [] [] == some (some ([],[],[]))
#guard showLex script [] [true] == some (some ([],[semi],[true]))
#guard showLex script [] [true,false] == some none
#guard showLex script [59] [false] == some (some ([semi],[semi],[false]))
#guard showLex script [59] [true,false] == some (some ([semi],[semi,semi],[true,false]))
#guard showLex script [59] [] == some none
#guard showLex script [59] [false,false,true] == some none
#guard showLex script [49,120] [false] == some none

private def comment : Source := [47,42,13,10,42,47,32]
private def postComment : Token := ⟨[59],true,comment⟩

#guard showLex debug (keyword.text ++ comment ++ [59,32]) [false,false] ==
  some (some ([keyword,postComment],[keyword,postComment],[false,false]))
#guard showLex debug (keyword.text ++ comment ++ [59,32]) [false,true,true] ==
  some (some ([keyword,postComment],[keyword,semi,postComment,semi],[false,true,false,true]))

private def lookFor (ctx : ContextOracle {} g [] CheckFailure) (src : Source) (marks : List Bool)
    (strategy : InsertionStrategy := .copyFirst) : Option (Option Grammar.Stream) :=
  (searchContextual find ctx src
    (fun a => .ok (if a.marks == marks then some a.tokens else none)) strategy).toOption

#guard lookFor debug keyword.text [false,true] == some (some [keyword,semi])
#guard lookFor debug keyword.text [false,true] .direct == some none
#guard lookFor debug (keyword.text ++ [59]) [false,true,false] == some none
#guard lookFor debug (keyword.text ++ [59]) [false,true,false] .unpruned ==
  some (some [keyword,semi,semi])
#guard lookFor debug (keyword.text ++ [10,59]) [false,true,false] ==
  some (some [keyword,semi,⟨[59],true,[10]⟩])

/-- Before insertion, the debugger statement permits only a semicolon.
The original slash is rejected independently of every possible suffix. -/
private def rejectSlash : RejectOracle {} .Script [] CheckFailure := fun before old =>
  if hit : before = [keyword] ∧ old.text.map Fin.val ≠ [59] then
    .ok (some ⟨by intro suffix; rw [hit.1]; exact Debugger.onlySemicolon hit.2⟩)
  else .ok none

private def regexp : Token := ⟨[47,114,47,103],true,[10]⟩
private def switched := keyword.text ++ [10] ++ regexp.text

#guard showLex script switched [false,true,true] rejectSlash ==
  some (some ([keyword,regexp],[keyword,semi,regexp,semi],[false,true,false,true]))
#guard showLex script switched [false,true,true] == some none

theorem goal_not_queried (find : Lookup c ε) (a b : StableGoal.Oracle c goal args ε)
    (before : Grammar.Stream) (first : Bool) (src : Source) (safe : first || StableGoal.stable src) :
    StableGoal.select find a before first src = StableGoal.select find b before first src := by
  simp only [StableGoal.select,safe,Bool.true_or,↓reduceDIte]

theorem matching_scans (full : Contextual c goal args src) (fast : FastContextual c goal args src)
    (same : full.marks = fast.marks) :
    full.original = fast.original ∧ full.tokens = fast.tokens := by
  obtain ⟨original,tokens⟩ := fast_same fast full same.symm
  exact ⟨original.symm,tokens.symm⟩

private def unqueried : StableGoal.Oracle {} .Script [] CheckFailure :=
  fun _ _ _ => .error .exhausted

private def fastLex (ctx : StableGoal.Oracle {} .Script [] CheckFailure)
    (src : Source) (bits : List Bool) (reject : RejectOracle {} .Script [] CheckFailure := noRejections) :
    Option (Option (Grammar.Stream × Grammar.Stream × List Bool)) :=
  (lexContextualFast find ctx src bits reject).toOption.map
    (fun result => result.map fun a => (a.original,a.tokens,a.marks))

-- The initial token is independent even at a slash. Later slashes and
-- closing braces need evidence. Strings containing either character
-- do not require any extra syntactic oracle calls.
private def simple : Token := ⟨[97],false,[]⟩
private def quoted : Token := ⟨[34,47,125,34],true,[10]⟩

#guard fastLex unqueried (simple.text ++ [10] ++ quoted.text) [false,true,true] ==
  some (some ([simple,quoted],[simple,semi,quoted,semi],[false,true,false,true]))
#guard fastLex unqueried [32,13,10] [] == some (some ([],[],[]))
#guard fastLex unqueried [35,33,120,10,97] [false] ==
  some (some ([⟨[97],true,[35,33,120,10]⟩],[⟨[97],true,[35,33,120,10]⟩],[false]))
#guard fastLex unqueried [97,47,98] [false,false,false] == none
#guard fastLex unqueried [97,125] [false,false] == none
#guard fastLex unqueried [47,120,47] [false] ==
  some (some ([⟨[47,120,47],false,[]⟩],[⟨[47,120,47],false,[]⟩],[false]))
#guard fastLex (StableGoal.ofOracle script) switched [false,true,true] rejectSlash ==
  some (some ([keyword,regexp],[keyword,semi,regexp,semi],[false,true,false,true]))

-- The specialized oracle needs only the regexp bit at the slash.
-- The suffix-independent disallowance comes from the checked prefix test.
private def oneBit : StableGoal.Oracle {} .Script [] CheckFailure :=
  fun before first src => selectAt (by decide) before first src
    (fun t test => ask {} .Script [] before t [] none test 200000)

#guard fastLex oneBit switched [false,true,true]
  (rejectOracle (by decide) (tests {} .Script [] 200000)) ==
  some (some ([keyword,regexp],[keyword,semi,regexp,semi],[false,true,false,true]))

-- A user callback can decline a lexical candidate and request the
-- next path. The syntactic proof remains separate from these choices.
#guard (searchContextualFast find unqueried [97,10,98]
  (fun a => .ok (if a.marks == [false,true,false,true] then some a.tokens else none))).toOption ==
  some (some [simple,semi,⟨[98],true,[10]⟩,semi])

end Checks.ChartContextual
