import Ecma262.Grammar.Chart.Prefix.Total
import Ecma262.Grammar.Chart.Prefix

namespace Checks.ASIAcross
open Ecma262 Ecma262.Grammar Chart ASI

private def keyword : Token := {text := [108,101,116]}
private def bracket : Token := ⟨[91],true,[10]⟩
private def varToken : Token := {text := [118,97,114]}
private def answer {P : Prop} (r : Except ε (Decidable P)) : Option Bool :=
  r.toOption.map fun d => @decide _ d

/- The exact same tail can follow a variable declaration, but the
ExpressionStatement lookahead in a single Statement excludes it. -/
#guard LexicalDeterminism.across [keyword] bracket
#guard LexicalDeterminism.across [varToken,keyword] bracket
#guard answer ((tests {} .Statement [] 200000).preserves [keyword] bracket) == some false
#guard answer ((tests {} .Statement [] 200000).preserves [varToken,keyword] bracket) == some true
#guard answer ((totalTests {} .Statement []).preserves [keyword] bracket) == some false
#guard answer ((totalTests {} .Statement []).preserves [varToken,keyword] bracket) == some true

end Checks.ASIAcross
