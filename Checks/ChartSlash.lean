import Ecma262.Grammar.Chart.Combined

namespace Checks.ChartSlash
open Ecma262 Grammar Grammar.Chart

private def source (s : String) : Source :=
  s.toList.map (fun ch => ⟨ch.val.toNat,by have := ch.valid; omega⟩)

private def cfg : Config := {annexB := true}

#guard !Slash.repeated (source "// one\n/* two */\n// three\n/* four */")
#guard Slash.repeated (source "f(/abc/);g(/def/);")
#guard !Slash.literal (source "/=")
#guard Slash.literal (source "/[/]/gu")

-- Exercise the deferred context proof independently of the fallback.
private def direct (s : String) : Option Stream := do
  let p ← Slash.scan cfg .Script [] rfl 200000 [] true [] (source s)
  let .ok (.yes d) := Combined.verdict cfg .Script [] p.tokens 200000 | none
  let checked := Slash.certified p d
  let .ok (some _) := Combined.candidate rfl 200000 checked | none
  return checked.tokens

#guard (direct "/* / */ /a/;\n// /\n/b/g;").map (fun ts => ts.map Token.text) ==
  some [source "/a/",[59],source "/b/g",[59]]
#guard (direct "x=/\\1/;y=/[a/]/g;").isSome
#guard (direct "x=/a/;y=/b/;z=1/2/3/4/5;").isNone

private def result (s : String) (fuel := 200000) : Option Bool :=
  (Combined.read cfg .Script [] rfl (source s) fuel).toOption.map Option.isSome

-- A wrong guess permits ordinary division and ASI to take over.
#guard result "x=/a/;y=/b/;z=1/2/3/4/5;" == some true
#guard result "f(/a/)\ng(/b/)" == some true
#guard result "a=/a/;b=/b/; c=;" == some false
#guard result "x=/a/;y=/b/;" 0 == none

end Checks.ChartSlash
