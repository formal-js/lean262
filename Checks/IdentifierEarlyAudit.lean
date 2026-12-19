import Ecma262.Grammar.IdentifierEarlyAudit
import Ecma262.Grammar.Chart.Source

namespace Checks.IdentifierEarlyAudit
open Ecma262 Ecma262.Grammar Grammar.TokenAudit Grammar.IdentifierEarlyAudit
open Grammar.SourceCode (Entry)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- All parses of an escaped unconditional keyword fail the syntactic
identifier check even in otherwise unrestricted non-strict code. -/
theorem escaped_keyword (role : k ∈ roles) (t : Token)
    (raw : t.text = [105,92,117,48,48,54,54])
    (d : Parse c k args [t]) (strict goal json : Bool) :
    ExpressionErrors.checkPrimary strict goal json (root d) = .error .syntaxError := by
  have read : Reading t.text [] [105,102] := by
    rw [raw]
    exact .more rfl (.more rfl .stop)
  rw [(exact_result role d read strict goal json).1]
  intro bad
  rcases bad.2.2.2.2.2 (by decide) with h|h <;> contradiction

/-- A grammar miss and an early error are deliberately distinct.
Each successful test obtains a certified lexical, ASI and supplemental
parse of the original source before running the source-level checks. -/
private def early (text : String) (entry : Entry := .script) : Option Bool :=
  let src : Source := text.toList.map fun x => ⟨x.val.toNat,by have := x.valid;omega⟩
  match Chart.readSource (entry.config {}) entry.goal [] (by cases entry <;> rfl) src 200000 with
  | .ok (some d) =>
    match SourceCode.check entry {} d.val with
    | .ok () => some true
    | .error .syntaxError => some false
    | _ => none
  | _ => none

#guard early "var i\\u0066;" == some false
#guard early "o.i\\u0066;" == some true
#guard early "var \\u0030;" == some false
#guard early "var l\\u0065t;" == some true
#guard early "let l\\u0065t;" == some false
#guard early "a: \\u0061: ;" == some false
#guard early "a: {break \\u0061;}" == some true
#guard early "a: for(;;)continue \\u0061;" == some true
#guard early "function f(x,\\u0078){}" == some true
#guard early "function f(x,\\u0078){'use strict';}" == some false
#guard early "function ev\\u0061l(){'use strict';}" == some false
#guard early "function f(\\u0061rguments){'use strict';}" == some false
#guard early "'use strict';ev\\u0061l;" == some true
#guard early "'use strict';ev\\u0061l = x;" == some false
#guard early "function* g(yi\\u0065ld){}" == some false
#guard early "async function f(awa\\u0069t){}" == some false
#guard early "function f(awa\\u0069t){}" == some true
#guard early "function f(awa\\u0069t){}" .module == some false
#guard early "var ev\\u0061l;" (.eval (some {callerStrict := true})) == some false
#guard early "var ev\\u0061l;" (.eval none) == some true

end Checks.IdentifierEarlyAudit
