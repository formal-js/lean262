import Ecma262.Grammar.Chart.Budget
import Ecma262.Grammar.Chart.Total
import Ecma262.Runtime.SourceAgreement.Theorem

namespace Checks.SingleExpression
open Ecma262 Ecma262.Grammar Chart Runtime

/-- The pre-optimization reader, including both kinds of fallback. -/
private def baseline (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fuel : Nat) :
    Total.Answer (ASI.RefinedText c goal args src) :=
  match hit : Combined.read c goal args syn src fuel with
  | .ok (some t) => .yes t.val t.property
  | .ok none => .no fun _ ok => ok.derivation.excludes_failure (Combined.rejected hit)
  | .error _ => Total.unfiltered (resolveSource c goal args syn src fuel)

/-- The result, including all stored nodes and source spans, is the same
for every budget, even when the original fast chart would exhaust. -/
theorem unchanged (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fuel : Nat) :
    totalReadSource c goal args syn src fuel = baseline c goal args syn src fuel := by
  rw [sized_eq]
  unfold readAtBudget
  split
  · rename_i _ found
    obtain rfl := Chart.SingleExpression.only_script found
    exact SourceAgreement.Internal.answer SourceAgreement.fixed syn rfl _ _
  · rfl

private def source (s : String) : Source :=
  s.toList.map fun ch => ⟨ch.val.toNat,by have := ch.valid; omega⟩

private def direct (s : String) (cfg : Config := {}) : Option Stream :=
  (Chart.SingleExpression.read cfg .Script [] (source s) 0).map (·.val.span)

/-- The written span contains the literal only. The semicolon belongs
to the augmented parse, as certified by script_steps. -/
private def intact (s : String) (cfg : Config := {}) : Bool :=
  direct s cfg == some [⟨source s,false,[]⟩]

#guard intact "/a/"
#guard intact "/[a-z/]+\\/+/gui"
#guard intact "/[][^\\]x]/u"
#guard intact "/\\1\\07/" {annexB := true}
#guard intact "/😀/v"
#guard intact "/[/][/]/"
#guard intact "/\\\\/"

-- Pattern and flag validity are checked after source parsing.
#guard intact "/(/"
#guard intact "/a/gg"
#guard intact "/b/$α"
#guard (Chart.SingleExpression.read {} .Script [] [47,0xd800,47] 0).isSome

-- Malformed or incomplete lexical tokens never produce a shortcut.
#guard (direct "//").isNone
#guard (direct "/*x*/").isNone
#guard (direct "/[a/").isNone
#guard (direct "/abc\\/").isNone
#guard (direct "/\\\n/").isNone
#guard (direct "/x\r/").isNone
#guard (direct "/[x\u2028]/").isNone
#guard (direct "/\u2029/").isNone

private def token (text : String) (line : Bool) (leading : String) : Token :=
  ⟨source text,line,source leading⟩

-- Leading trivia is retained. Final trivia is discarded. A written
-- semicolon survives restoration even after a restricted-token check.
#guard direct "/a/;" == some [token "/a/" false "",token ";" false ""]
#guard direct "/a/\n" == some [token "/a/" false ""]
#guard direct "/a/\n;" == some [token "/a/" false "",token ";" true "\n"]
#guard direct "  /a/ /* x */ ;\n" == some [token "/a/" false "  ",token ";" false " /* x */ "]
#guard direct "/*\n*/ /a//**/;" == some [token "/a/" true "/*\n*/ ",token ";" false "/**/"]
#guard direct "/a/// x\r\n ;// trailing" == some [token "/a/" false "",token ";" true "// x\r\n "]
#guard direct "#!test\n/abc/g /*\n*/; " ==
  some [token "/abc/g" true "#!test\n",token ";" true " /*\n*/"]
#guard direct "// leading\n/foo/v\u2028;\u2029" ==
  some [token "/foo/v" true "// leading\n",token ";" true "\u2028"]
#guard direct "/a/α$9;" == some [token "/a/α$9" false "",token ";" false ""]
#guard direct "/[\\]/]\\//g;" == some [token "/[\\]/]\\//g" false "",token ";" false ""]
#guard direct "<!--lead\n/x/\n-->end" {annexB := true} == some [token "/x/" true "<!--lead\n"]
#guard (direct "<!--lead\n/x/\n-->end").isNone
#guard (direct " #!late\n/a/").isNone
#guard (direct "/a/\n/a/").isNone
#guard (direct "/a/;;").isNone
#guard (direct "/a/*unclosed").isNone
#guard (direct "/a/ /*unclosed").isNone

-- Larger scripts and other entry goals keep their normal parsing paths.
#guard (direct "/a/.test(y)").isNone
#guard (direct "/a/ / b").isNone
#guard (Chart.SingleExpression.read {} .Module [] (source "/a/") 100).isNone

end Checks.SingleExpression
