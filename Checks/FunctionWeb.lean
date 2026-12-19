import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.FunctionWeb
open Ecma262 Grammar Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 4600000

private def web : SourceCode.Features := {annexB := true, callTargets := true, catchVariables := true}

private def source (input : String) : Source :=
  input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

private def script (s : String) (f : SourceCode.Features := {}) :=
  StatementAudit.Fragment.checkSource f (source s)
private def mod (s : String) := ModuleCoverage.Fragment.checkSource web (source s)

#guard script "function f(o){while(o){with(o)return a;}}" == some true
#guard script "(function(o){with(o)return a;});" == some true
#guard script "let f=o=>{with(o)return a;};" == some true
#guard script "({m(o){with(o)return a;}});" == some true
#guard script "function f(o){for(var k=1 in o)return k;}" web == some true
#guard script "({*m(){try{}catch(e){var e;yield e;}}});" web == some true
#guard script "function f(){'use strict';with(o)g();}" web == none
#guard script "({m(){'use strict';with(o)g();}});" web == none
#guard script "class C{static{try{}catch(e){var e;}}}" web == some true
#guard script "class C{m(){with(o)g();}}" web == none
#guard mod "export function f(){try{}catch(e){var e;}}" == some true
#guard mod "export const f=o=>{with(o)return a;};" == none

end Checks.FunctionWeb
