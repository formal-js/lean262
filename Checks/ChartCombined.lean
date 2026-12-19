import Ecma262.Grammar.Chart.Total
import Ecma262.Grammar.TriviaAudit.WebSpace.Examples
import Ecma262.Grammar.TriviaAudit.WebFast.Examples

namespace Checks.ChartCombined
open Ecma262 Grammar Grammar.Chart
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {c : Config} {goal : NT} {args : List Argument} {src : Source}
    {budget : Nat} {syn : LexicalAudit.syntactic goal = true}

/-- A checked negative answer rules out even a primary parse. A
successful refined parse cannot be hidden by budget or choice of roles. -/
theorem no_false_negative (parsed : TextDerivation c goal args src tree) :
    Combined.read c goal args syn src budget ≠ .ok none :=
  fun no => parsed.excludes_failure (Combined.rejected no)

theorem blocked_every_budget (bad : ParseFailure c goal args src) :
    ∀ n t, Combined.read c goal args syn src n ≠ .ok (some t) := by
  intro n t _
  exact t.property.derivation.excludes_failure bad

private def token (s : Source) (line : Bool := false) : Token := ⟨s,line,[]⟩

theorem paren (i : Nat) :
    let call := [token [102], token [40], token [41]]
    let loop := [token [100,111], token [59], token [119,104,105,108,101], token [40],
      token [120], token [41]]
    InsertionStrategy.guided i call (some (token [120])) = [false] ∧
    InsertionStrategy.guided i loop (some (token [120])) = [false,true] ∧
    InsertionStrategy.guided i call (some (token [125])) = [false,true] ∧
    InsertionStrategy.guided i call (some (token [120] true)) = [false,true] :=
  ⟨rfl,rfl,rfl,rfl⟩

private def source (s : String) : Source :=
  s.toList.map (fun ch => ⟨ch.val.toNat,by have := ch.valid;omega⟩)

private def trial (s : String) (budget := 200000) : Option Bool :=
  (Combined.read {} .Script [] rfl (source s) budget).toOption.map Option.isSome

#guard trial "f()x;" == some false
#guard trial "do;while(x)y;" == some true
#guard trial "f()/*\n*/x;" == some true
#guard trial "f()/*x*/y;" == some false
#guard trial "if(x)" == some false
#guard trial "function f([...x=[]]){}" == some false
#guard trial "function f([...x]){return\nx}" == some true
#guard trial "let \\u{61} = 1; a" == some true
#guard trial "x" 0 == none


/-- Recovery is tested in isolation to keep the complete fallback from
masking a bad choice of candidate positions. -/
private def recover (s : String) (n := 8) :=
  (Recovery.attempt {} .Script [] rfl (source s) 200000 n []).isSome

#guard recover "var t = class { *m(){ yield 0; } }\nt;"
#guard recover "let a=1\nlet b=2\na+b"
#guard !recover "let a=1\nlet b=2\na+b" 2
#guard recover "function f(){return 1}\nf()"
#guard recover "v\n++w;"
#guard recover "var x=\n(1);"
#guard !recover "throw\n0;"
#guard !recover "if(true)\nelse;"
#guard !recover "let a=1 a;"
#guard (Recovery.attempt {moduleGoal := true} .Module [] rfl
  (source "export let x=1\nexport let y=x+1;") 200000 8 []).isSome

private def impossible (s : String) :=
  (LexicalFailure.reject {} .Script [] (source s) 200000).isSome

#guard impossible "/* header */ class C{static #x(){} static{let d=@C.#x;}}"
#guard impossible "function f() { return 0 }\nlet a = 1\n@"
#guard impossible "let a = 2;\n\x01"
#guard !impossible "let s='@'; // @"
#guard !impossible "/* @ */ let a = 1;"
#guard !impossible "let r=/@/;"
#guard !impossible "let text=\u0060a${1}@\u0060;"
#guard !impossible "let a = 1\nlet b = 2;"

end Checks.ChartCombined
