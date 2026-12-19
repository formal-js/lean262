import Ecma262.Grammar.TokenAudit.FastNumeric
import Ecma262.Grammar.Chart.Verify

namespace Checks.NumericLexeme
open Ecma262 Grammar Grammar.Chart TokenAudit.FastNumeric

private def source (s : String) : Source :=
  s.toList.map fun ch => ⟨ch.val.toNat,by have := ch.valid; omega⟩

/-- No permission to examine even one code point past the candidate
with the chart. The scanner still has to prove the follower condition. -/
private def bounded (cfg : Config) (n : Nat) : Lookup cfg CheckFailure :=
  fun q => if q.src.length ≤ n then lookup cfg 20000 q else .error .exhausted

private def probe (cfg : Config) (s more : String) : Bool :=
  let find := bounded cfg (source s).length
  match scan find .initial (source (s ++ more)) with
  | some (.found chunk rest _ (.isFalse _)) => chunk == source s && rest == source more
  | _ => false

#guard probe {} "0" " >> 7"
#guard probe {} "129" ";"
#guard probe {} "1_000.12e-3" "/* following comment */"
#guard probe {} "0xff_ffn" "]"
#guard probe {} "0o71" ":"
#guard probe {} "0b1010_0001" ")"
#guard probe {annexB := true} "077" ","
-- Legacy octal is a lexical production. Strict code rejects it later.
#guard probe {} "077" ","
#guard probe {strict := true} "077" ","
#guard !(probe {} "1" "$")
#guard !(probe {} "1" "π")
#guard !(probe {} "1" "\\u0061")
#guard !(probe {} "1" "n2")
#guard !(probe {} "0x1_n" ";")
#guard !(probe {} "1e+" ";")
#guard !(probe {} "1_" ";")

end Checks.NumericLexeme
