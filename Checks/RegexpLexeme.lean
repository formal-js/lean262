import Ecma262.Grammar.Chart.Contextual.Fast

namespace Checks.RegexpLexeme
open Ecma262 Ecma262.Grammar Chart

private def baseline (find : Lookup c ε) (g : Goal) (source : Source) :
    Except ε (Lexeme c g source) :=
  match TriviaAudit.fastTrivia c g source <|> TokenAudit.fullIdentifierFast c g source <|>
      TokenAudit.stringFast c g source <|> TokenAudit.punctuationFast c g source with
  | some hit => .ok hit
  | none => Chart.longest find g source

/-- Any earlier scanner result, including a certified absence, is
preserved exactly. A conclusive token can replace chart exhaustion. -/
theorem preserves {find : Lookup c ε} {answer : Lexeme c g src}
    (old : baseline find g src = .ok answer) : fastLongest find g src = .ok answer := by
  unfold baseline at old
  unfold fastLongest
  split <;> rename_i eq <;> rw [eq] at old
  · exact old
  · exact TokenAudit.FastNumeric.preserves (Chart.SingleExpression.preserves old)

private def source (s : String) : Source :=
  s.toList.map fun ch => ⟨ch.val.toNat,by have := ch.valid; omega⟩

/-- With the full chart unavailable, require an exact non-trivia lexical
answer, keeping the unconsumed suffix verbatim. -/
private def probe (g : Goal) (s : String) : Option (Source × Source) :=
  match fastLongest (c := {annexB := true}) (fun _ => .error ()) g (source s) with
  | .ok (.found chunk rest _ (.isFalse _)) => some (chunk,rest)
  | _ => none

private def splitAt (g : Goal) (s t : String) : Bool :=
  probe g (s ++ t) == some (source s,source t)

#guard splitAt .initial "/a/" ".test(x)"
#guard splitAt .regexp "/a/g" " / 2"
#guard splitAt .regexpOrTail "/a/" "}`"
#guard splitAt .initial "/[/]/v" "/*comment*/;"
#guard splitAt .regexp "/[\\]/]/u" ";"
#guard splitAt .regexp "/x\\/y/" ",z"
#guard splitAt .regexpOrTail "/a/α$9" "\n/b/"
#guard splitAt .initial "/a/gg" "?x:y"
#guard splitAt .regexp "/=/g" "&& y"
#guard splitAt .div "/=" "a/"
#guard splitAt .divOrTail "/" "a/"
#guard (probe .regexpOrTail "//comment").isNone
#guard (probe .initial "/*comment*/").isNone
#guard (probe .regexp "/[abc/").isNone
#guard (probe .regexp "/a\n/").isNone
#guard (probe .regexp "/unterminated").isNone

end Checks.RegexpLexeme
